#![forbid(unsafe_code)]

mod deserialization;
mod dump;
pub mod serial;
pub mod xpr7;

use serde::{Deserialize, Serialize};
use slotmap::{SlotMap, new_key_type};
use std::collections::{HashMap, HashSet, hash_map::Entry};

new_key_type! {
    pub struct AgentId;
    pub struct PortId;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Deserialize, Serialize)]
pub struct SymbolId(pub usize);

pub struct Port {
    pub owner: Option<AgentId>,
    pub peer: Option<PortId>,
}

pub struct Agent {
    pub symbol: SymbolId,
    pub principal_port: PortId,
    pub auxiliary_ports: Vec<PortId>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TemplatePort {
    PrincipalPort(usize),
    AuxiliaryPort(usize, usize),
    BoundarySlot(usize),
}

pub type TemplateWire = [TemplatePort; 2];

#[derive(Default, Deserialize)]
pub struct GraphTemplate {
    pub agents: Vec<SymbolId>,
    pub wires: Vec<TemplateWire>,
}

#[derive(Default)]
pub struct InteractionSystem {
    arities: Vec<usize>,
    rules: HashMap<(SymbolId, SymbolId), GraphTemplate>,
}

impl InteractionSystem {
    pub fn add_symbol(&mut self, arity: usize) -> SymbolId {
        let id = SymbolId(self.arities.len());
        self.arities.push(arity);
        id
    }

    fn arity(&self, id: SymbolId) -> Result<usize, &'static str> {
        self.arities.get(id.0).copied().ok_or("Unknown symbol")
    }

    pub fn add_rule(
        &mut self,
        left: SymbolId,
        right: SymbolId,
        mut replacement: GraphTemplate,
    ) -> Result<(), &'static str> {
        let a = self.arity(left)?;
        let b = self.arity(right)?;
        self.validate_graph(&replacement, a.checked_add(b).ok_or("Rule arity overflow")?)?;

        let key = if left > right {
            for port in replacement.wires.iter_mut().flatten() {
                if let TemplatePort::BoundarySlot(slot) = port {
                    *slot = if *slot < a { b + *slot } else { *slot - a };
                }
            }
            (right, left)
        } else {
            (left, right)
        };
        let Entry::Vacant(entry) = self.rules.entry(key) else {
            return Err("A rule already exists for this pair of symbols");
        };
        entry.insert(replacement);
        Ok(())
    }

    fn validate_graph(&self, graph: &GraphTemplate, boundary: usize) -> Result<(), &'static str> {
        use TemplatePort::{AuxiliaryPort, BoundarySlot, PrincipalPort};

        let mut required = boundary;
        for &symbol in &graph.agents {
            required = required
                .checked_add(self.arity(symbol)?)
                .and_then(|n| n.checked_add(1))
                .ok_or("Graph arity overflow")?;
        }
        if required != graph.wires.len() * 2 {
            return Err("The graph must connect every port exactly once");
        }
        let mut seen = HashSet::with_capacity(required);
        for &port in graph.wires.iter().flatten() {
            let valid = match port {
                PrincipalPort(i) => i < graph.agents.len(),
                AuxiliaryPort(i, j) => graph.agents.get(i).is_some_and(|id| j < self.arities[id.0]),
                BoundarySlot(i) => i < boundary,
            };
            if !valid || !seen.insert(port) {
                return Err("An endpoint is invalid or duplicated");
            }
        }
        Ok(())
    }
}

#[derive(Debug, Default, PartialEq, Eq, Serialize)]
pub struct Stats {
    pub total_interactions: usize,
    pub interactions_per_round: Vec<usize>,
}

#[derive(Clone, Copy)]
struct ActivePair<'system> {
    left: AgentId,
    right: AgentId,
    rule: &'system GraphTemplate,
}

pub struct InteractionNet<'system> {
    current: Vec<ActivePair<'system>>,
    next: Vec<ActivePair<'system>>,
    system: &'system InteractionSystem,
    roots: Vec<PortId>,
    pub agents: SlotMap<AgentId, Agent>,
    pub ports: SlotMap<PortId, Port>,
}

impl<'system> InteractionNet<'system> {
    pub fn for_system(system: &'system InteractionSystem) -> Self {
        Self {
            system,
            current: Vec::new(),
            next: Vec::new(),
            roots: Vec::new(),
            agents: SlotMap::with_key(),
            ports: SlotMap::with_key(),
        }
    }

    pub fn add_root(&mut self) -> PortId {
        let root = self.ports.insert(Port {
            owner: None,
            peer: None,
        });
        self.roots.push(root);
        root
    }

    pub fn add_agent(&mut self, symbol: SymbolId) -> AgentId {
        let arity = self
            .system
            .arity(symbol)
            .expect("The interaction system has no such symbol");
        self.agents.insert_with_key(|owner| {
            let mut allocate = || {
                self.ports.insert(Port {
                    owner: Some(owner),
                    peer: None,
                })
            };
            Agent {
                symbol,
                principal_port: allocate(),
                auxiliary_ports: (0..arity).map(|_| allocate()).collect(),
            }
        })
    }

    pub fn chase(&self, port: PortId) -> Option<PortId> {
        self.ports[port].peer
    }

    pub fn connect(&mut self, a: PortId, b: PortId) {
        assert_ne!(a, b, "A port cannot be wired to itself");
        let (x, y) = (&self.ports[a], &self.ports[b]);
        assert!(
            x.peer.is_none() && y.peer.is_none(),
            "Port already connected"
        );
        let owners = (x.owner, y.owner);
        self.ports[a].peer = Some(b);
        self.ports[b].peer = Some(a);

        let (Some(i), Some(j)) = owners else { return };
        let x = &self.agents[i];
        let y = &self.agents[j];
        if x.principal_port != a || y.principal_port != b {
            return;
        }

        let (left, right, key) = if (x.symbol, i) <= (y.symbol, j) {
            (i, j, (x.symbol, y.symbol))
        } else {
            (j, i, (y.symbol, x.symbol))
        };
        if let Some(rule) = self.system.rules.get(&key) {
            self.next.push(ActivePair { left, right, rule });
        }
    }

    pub fn normalize(&mut self) -> Stats {
        let mut stats = Stats::default();
        loop {
            let count = self.reduce_round();
            if count == 0 {
                return stats;
            }
            stats.total_interactions += count;
            stats.interactions_per_round.push(count);
        }
    }

    pub fn reduce_round(&mut self) -> usize {
        std::mem::swap(&mut self.current, &mut self.next);
        let count = self.current.len();
        for i in 0..count {
            self.contract(self.current[i]);
        }
        self.current.clear();
        count
    }

    fn instantiate(
        &mut self,
        graph: &GraphTemplate,
        mut boundary: impl FnMut(&mut Self, usize) -> Option<PortId>,
    ) {
        let agents: Vec<_> = graph.agents.iter().map(|&s| self.add_agent(s)).collect();
        for wire in &graph.wires {
            let [a, b] = wire.map(|endpoint| match endpoint {
                TemplatePort::PrincipalPort(i) => Some(self.agents[agents[i]].principal_port),
                TemplatePort::AuxiliaryPort(i, j) => {
                    Some(self.agents[agents[i]].auxiliary_ports[j])
                }
                TemplatePort::BoundarySlot(slot) => boundary(self, slot),
            });
            if let (Some(a), Some(b)) = (a, b) {
                self.connect(a, b);
            }
        }
    }

    fn contract(&mut self, pair: ActivePair<'system>) {
        let ActivePair { left, right, rule } = pair;
        let split = self.agents[left].auxiliary_ports.len();
        self.instantiate(rule, |net, slot| {
            let old = if slot < split {
                net.agents[left].auxiliary_ports[slot]
            } else {
                net.agents[right].auxiliary_ports[slot - split]
            };
            let peer = net.ports[old].peer.take()?;
            net.ports[peer].peer = None;
            Some(peer)
        });

        for id in [left, right] {
            let agent = self
                .agents
                .remove(id)
                .expect("Missing agent in active pair");
            self.ports.remove(agent.principal_port);
            for port in agent.auxiliary_ports {
                self.ports.remove(port);
            }
        }
    }
}
