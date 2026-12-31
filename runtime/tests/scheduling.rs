use pts_rk_runtime::{
    GraphTemplate, InteractionNet, InteractionSystem, PortId, SymbolId,
    TemplatePort::{BoundarySlot, PrincipalPort},
    TemplateWire,
};

fn pair(
    net: &mut InteractionNet,
    left_symbol: SymbolId,
    right_symbol: SymbolId,
) -> (PortId, PortId) {
    let a = net.add_agent(left_symbol);
    let b = net.add_agent(right_symbol);
    (net.agents[a].principal_port, net.agents[b].principal_port)
}

fn splice(i: usize, j: usize) -> TemplateWire {
    [BoundarySlot(i), BoundarySlot(j)]
}

#[test]
fn adjacent_splices_activate_existing_principals_only_in_the_next_round() {
    let mut system = InteractionSystem::default();
    let source = system.add_symbol(0);
    let sink = system.add_symbol(0);
    let left_symbol = system.add_symbol(1);
    let right_symbol = system.add_symbol(1);
    system
        .add_rule(source, sink, GraphTemplate::default())
        .unwrap();
    system
        .add_rule(
            left_symbol,
            right_symbol,
            GraphTemplate {
                agents: vec![],
                wires: vec![splice(0, 1)],
            },
        )
        .unwrap();

    for reverse_order in [false, true] {
        let mut net = InteractionNet::for_system(&system);
        let (source_port, sink_port) = pair(&mut net, source, sink);
        let mut tail = source_port;
        let mut pairs = [
            pair(&mut net, left_symbol, right_symbol),
            pair(&mut net, left_symbol, right_symbol),
        ];
        for (a, b) in pairs {
            let input_port = net.agents[net.ports[a].owner.unwrap()].auxiliary_ports[0];
            let output_port = net.agents[net.ports[b].owner.unwrap()].auxiliary_ports[0];
            net.connect(input_port, tail);
            tail = output_port;
        }
        net.connect(sink_port, tail);
        assert_eq!(net.reduce_round(), 0);
        if reverse_order {
            pairs.reverse();
        }
        for (a, b) in pairs {
            net.connect(b, a);
        }
        assert_eq!(net.reduce_round(), 2);
        assert_eq!(net.chase(sink_port), Some(source_port));
        assert_eq!(net.chase(source_port), Some(sink_port));
        assert_eq!(net.reduce_round(), 1);
        assert_eq!(net.reduce_round(), 0);
        assert!(net.agents.is_empty());
        assert!(net.ports.is_empty());
    }
}

#[test]
fn internal_wires_can_form_closed_loops_or_connect_two_splices() {
    let mut system = InteractionSystem::default();
    let left_symbol = system.add_symbol(2);
    let right_symbol = system.add_symbol(2);
    let source = system.add_symbol(0);
    system
        .add_rule(
            left_symbol,
            right_symbol,
            GraphTemplate {
                agents: vec![],
                wires: vec![splice(0, 2), splice(1, 3)],
            },
        )
        .unwrap();

    for close_loop in [true, false] {
        let mut net = InteractionNet::for_system(&system);
        let (p, q) = pair(&mut net, left_symbol, right_symbol);
        let [a, b] = net.agents[net.ports[p].owner.unwrap()].auxiliary_ports[..] else {
            unreachable!()
        };
        let [x, y] = net.agents[net.ports[q].owner.unwrap()].auxiliary_ports[..] else {
            unreachable!()
        };
        net.connect(p, q);
        net.connect(b, x);
        if close_loop {
            net.connect(a, y);
            assert_eq!(net.normalize().interactions_per_round, [1]);
            assert!(net.agents.is_empty());
            assert!(net.ports.is_empty());
        } else {
            let root = net.add_root();
            let agent = net.add_agent(source);
            let port = net.agents[agent].principal_port;
            net.connect(root, y);
            net.connect(a, port);
            assert_eq!(net.normalize().interactions_per_round, [1]);
            assert_eq!(net.chase(root), Some(port));
            assert_eq!(net.chase(port), Some(root));
            assert_eq!(net.ports.len(), 2);
        }
    }
}

#[test]
fn reversing_a_pair_preserves_each_boundary_slot() {
    let mut system = InteractionSystem::default();
    let unary_symbol = system.add_symbol(1);
    let binary_symbol = system.add_symbol(2);
    let outputs = [
        system.add_symbol(0),
        system.add_symbol(0),
        system.add_symbol(0),
    ];
    let rule = || GraphTemplate {
        agents: outputs.to_vec(),
        wires: (0..3)
            .map(|i| [PrincipalPort(i), BoundarySlot(i)])
            .collect(),
    };
    system
        .add_rule(binary_symbol, unary_symbol, rule())
        .unwrap();
    assert!(
        system
            .add_rule(unary_symbol, binary_symbol, rule())
            .is_err()
    );

    for reverse_order in [false, true] {
        let mut net = InteractionNet::for_system(&system);
        let (p, q) = pair(&mut net, binary_symbol, unary_symbol);
        let left_agent = net.ports[p].owner.unwrap();
        let right_agent = net.ports[q].owner.unwrap();
        let roots = [net.add_root(), net.add_root(), net.add_root()];
        net.connect(roots[0], net.agents[left_agent].auxiliary_ports[0]);
        net.connect(net.agents[left_agent].auxiliary_ports[1], roots[1]);
        net.connect(roots[2], net.agents[right_agent].auxiliary_ports[0]);
        if reverse_order {
            net.connect(q, p)
        } else {
            net.connect(p, q)
        }
        assert_eq!(net.normalize().interactions_per_round, [1]);
        for (root, expected_symbol) in roots.into_iter().zip(outputs) {
            let result = net.chase(root).unwrap();
            assert_eq!(
                net.agents[net.ports[result].owner.unwrap()].symbol,
                expected_symbol
            );
        }
    }
}

#[test]
fn same_symbol_rule_can_create_another_same_symbol_pair() {
    let mut system = InteractionSystem::default();
    let a = system.add_symbol(1);
    let b = system.add_symbol(0);
    system
        .add_rule(
            a,
            a,
            GraphTemplate {
                agents: vec![b, b],
                wires: vec![splice(0, 1), [PrincipalPort(0), PrincipalPort(1)]],
            },
        )
        .unwrap();
    system.add_rule(b, b, GraphTemplate::default()).unwrap();
    let mut net = InteractionNet::for_system(&system);
    let (p, q) = pair(&mut net, a, a);
    let x = net.ports[p].owner.unwrap();
    let y = net.ports[q].owner.unwrap();
    let left_root = net.add_root();
    let right_root = net.add_root();
    net.connect(left_root, net.agents[x].auxiliary_ports[0]);
    net.connect(right_root, net.agents[y].auxiliary_ports[0]);
    net.connect(q, p);
    assert_eq!(net.normalize().interactions_per_round, [1, 1]);
    assert!(net.agents.is_empty());
    assert_eq!(net.ports.len(), 2);
    assert_eq!(net.chase(left_root), Some(right_root));
    assert_eq!(net.chase(right_root), Some(left_root));
}

#[test]
#[should_panic(expected = "Port already connected")]
fn cannot_steal_a_connected_port() {
    let mut system = InteractionSystem::default();
    let tag = system.add_symbol(0);
    let mut net = InteractionNet::for_system(&system);
    let (a, b) = pair(&mut net, tag, tag);
    net.connect(a, b);
    assert_eq!(net.reduce_round(), 0);
    let root = net.add_root();
    net.connect(root, b);
}

#[test]
#[should_panic(expected = "A port cannot be wired to itself")]
fn cannot_connect_a_port_to_itself() {
    let system = InteractionSystem::default();
    let mut net = InteractionNet::for_system(&system);
    let root = net.add_root();
    net.connect(root, root);
}

#[test]
fn equal_symbols_use_the_same_boundary_order_from_both_directions() {
    let mut system = InteractionSystem::default();
    let a = system.add_symbol(1);
    let left_symbol = system.add_symbol(0);
    let right_symbol = system.add_symbol(0);
    system
        .add_rule(
            a,
            a,
            GraphTemplate {
                agents: vec![left_symbol, right_symbol],
                wires: vec![
                    [BoundarySlot(0), PrincipalPort(0)],
                    [BoundarySlot(1), PrincipalPort(1)],
                ],
            },
        )
        .unwrap();
    for reverse_order in [false, true] {
        let mut net = InteractionNet::for_system(&system);
        let (a, b) = pair(&mut net, a, a);
        let i = net.ports[a].owner.unwrap();
        let j = net.ports[b].owner.unwrap();
        let x = net.add_root();
        let y = net.add_root();
        net.connect(x, net.agents[i].auxiliary_ports[0]);
        net.connect(y, net.agents[j].auxiliary_ports[0]);
        if reverse_order {
            net.connect(b, a)
        } else {
            net.connect(a, b)
        }
        assert_eq!(net.reduce_round(), 1);
        let result = |r| net.agents[net.ports[net.chase(r).unwrap()].owner.unwrap()].symbol;
        assert_eq!(result(x), if i < j { left_symbol } else { right_symbol });
        assert_eq!(result(y), if i < j { right_symbol } else { left_symbol });
    }
}

#[test]
fn arity_only_systems_require_every_endpoint_exactly_once() {
    use serde_json::json;
    let mut definition = json!({
        "symbols":[{"arity":1}],
        "rules":[{"pair":[0,0],"agents":[0],"wires":[[[-1,0],[0,0]],[[0,1],[-1,1]]]}]
    });
    assert!(serde_json::from_value::<InteractionSystem>(definition.clone()).is_ok());
    for wires in [
        json!([[[-1, 0], [0, 0]]]),
        json!([[[-1, 0], [0, 0]], [[0, 1], [-1, 0]]]),
        json!([[[-1, 0], [0, 0]], [[0, 2], [-1, 1]]]),
        json!([[[-1, 0], [1, 0]], [[0, 1], [-1, 1]]]),
        json!([[[-1, 0], [0, 0]], [[0, 1], [-1, 2]]]),
    ] {
        definition["rules"][0]["wires"] = wires;
        assert!(serde_json::from_value::<InteractionSystem>(definition.clone()).is_err());
    }
}
