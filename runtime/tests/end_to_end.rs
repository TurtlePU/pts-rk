use pts_rk_runtime::{InteractionNet, InteractionSystem, PortId, SymbolId, TemplatePort};
use serde::Deserialize;
use serde_json::Value;
use std::{error::Error, fs::File, path::Path};

#[derive(Deserialize)]
struct Case {
    net: InputNet,
    expected_value: usize,
    expected_interactions: usize,
}

#[derive(Deserialize)]
struct InputNet {
    agents: Vec<SymbolId>,
    wires: Vec<[TemplatePort; 2]>,
}

fn check_numeral(net: &InteractionNet, root: PortId, expected_value: usize) {
    assert_eq!(net.agents.len(), expected_value + 1);
    assert_eq!(net.ports.len(), 2 * (expected_value + 1));
    let mut previous_port = root;
    for value in (0..=expected_value).rev() {
        let port = net
            .chase(previous_port)
            .expect("The numeral must be connected");
        assert_eq!(net.chase(port), Some(previous_port));
        let agent = &net.agents[net.ports[port].owner.unwrap()];
        assert_eq!(agent.principal_port, port);
        if value == 0 {
            assert_eq!(agent.symbol, SymbolId(0));
            break;
        }
        assert_eq!(agent.symbol, SymbolId(1));
        let [input] = agent.auxiliary_ports[..] else {
            panic!("A successor must have one input");
        };
        previous_port = input;
    }
}

fn evaluate(system: &InteractionSystem, path: &Path) -> Result<Value, Box<dyn Error>> {
    let case: Case = serde_json::from_reader(File::open(path)?)?;
    let mut net = InteractionNet::for_system(system);
    let root = net.add_root();
    let agents: Vec<_> = case
        .net
        .agents
        .into_iter()
        .map(|symbol| net.add_agent(symbol))
        .collect();
    for [a, b] in case.net.wires {
        let port = |endpoint| match endpoint {
            TemplatePort::PrincipalPort(i) => net.agents[agents[i]].principal_port,
            TemplatePort::AuxiliaryPort(i, j) => net.agents[agents[i]].auxiliary_ports[j],
            TemplatePort::BoundarySlot(0) => root,
            TemplatePort::BoundarySlot(_) => panic!("A numeral has only one output"),
        };
        net.connect(port(a), port(b));
    }

    let stats = net.normalize();
    check_numeral(&net, root, case.expected_value);
    assert_eq!(stats.total_interactions, case.expected_interactions);
    let mut buffer = Vec::new();
    net.dump_json(&stats, &mut buffer)?;
    Ok(serde_json::from_slice(&buffer)?)
}

#[test]
fn peano_arithmetic() {
    let system = serde_json::from_str(include_str!("systems/peano.json"))
        .expect("The Peano rules must form a valid interaction system");
    insta::glob!("cases/peano/*.json", |path| {
        let dump = evaluate(&system, path).expect("Failed evaluation");
        insta::assert_compact_json_snapshot!(dump);
    });
}

#[test]
fn roots_are_rewired_in_boundary_order() {
    let system = serde_json::from_str(include_str!("systems/peano.json")).unwrap();
    let mut net = InteractionNet::for_system(&system);
    let first_root = net.add_root();
    let second_root = net.add_root();
    let zero = net.add_agent(SymbolId(0));
    let duplicator = net.add_agent(SymbolId(4));
    let source = net.agents[zero].principal_port;
    let input = net.agents[duplicator].principal_port;
    let [left_output, right_output] = net.agents[duplicator].auxiliary_ports[..] else {
        unreachable!()
    };
    net.connect(input, source);
    net.connect(first_root, right_output);
    net.connect(second_root, left_output);

    let stats = net.normalize();
    assert_eq!(stats.interactions_per_round, [1]);
    assert_eq!(net.ports[first_root].owner, None);
    assert_eq!(net.ports[second_root].owner, None);
    let mut buffer = Vec::new();
    net.dump_json(&stats, &mut buffer).unwrap();
    let dump: Value = serde_json::from_slice(&buffer).unwrap();
    assert_eq!(
        dump["net"]["wires"],
        serde_json::json!([[[-1, 0], [1, 0]], [[-1, 1], [0, 0]]])
    );
    assert!(!net.ports.contains_key(left_output));
    assert!(!net.ports.contains_key(right_output));
    let first_result = net.chase(first_root).unwrap();
    let second_result = net.chase(second_root).unwrap();
    assert_ne!(first_result, second_result);
    assert_eq!(net.ports.len(), 4);
    assert_eq!(net.chase(first_result), Some(first_root));
    assert_eq!(net.chase(second_result), Some(second_root));
}

#[test]
fn dump_emits_each_undirected_wire_once_and_includes_free_ports() {
    let mut system = InteractionSystem::default();
    let symbol = system.add_symbol(2);
    let mut net = InteractionNet::for_system(&system);
    let first_agent = net.add_agent(symbol);
    let second_agent = net.add_agent(symbol);
    net.connect(
        net.agents[second_agent].principal_port,
        net.agents[first_agent].principal_port,
    );
    net.connect(
        net.agents[first_agent].auxiliary_ports[0],
        net.agents[second_agent].auxiliary_ports[1],
    );
    let a = net.add_root();
    let b = net.add_root();
    net.connect(b, a);
    let stats = net.normalize();
    assert_eq!(stats.total_interactions, 0);
    let mut buffer = Vec::new();
    net.dump_json(&stats, &mut buffer).unwrap();
    let dump: Value = serde_json::from_slice(&buffer).unwrap();
    assert_eq!(
        dump["net"]["wires"],
        serde_json::json!([
            [[0, 1], [1, 2]],
            [[0, 2], [-1, 2]],
            [[1, 1], [-1, 3]],
            [[-1, 0], [-1, 1]],
            [[0, 0], [1, 0]]
        ])
    );
}
