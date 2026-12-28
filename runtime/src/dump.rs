use crate::{InteractionNet, Stats, SymbolId};
use serde::Serialize;
use std::collections::HashMap;
use std::io::Write;

type Endpoint = (isize, usize);

#[derive(Serialize)]
struct NetDump {
    agents: Vec<SymbolId>,
    wires: Vec<[Endpoint; 2]>,
}

#[derive(Serialize)]
struct EvaluationDump<'stats> {
    net: NetDump,
    stats: &'stats Stats,
}

impl InteractionNet<'_> {
    pub fn dump_json(&self, stats: &Stats, writer: impl Write) -> serde_json::Result<()> {
        let agents = self.agents.values().map(|a| a.symbol).collect();
        let mut order = Vec::with_capacity(self.ports.len());
        for (i, agent) in self.agents.values().enumerate() {
            for (j, &port) in agent.auxiliary_ports.iter().enumerate() {
                order.push((port, (i as isize, j + 1)));
            }
        }
        for (i, &root) in self.roots.iter().enumerate() {
            order.push((root, (-1, i)));
        }
        for (i, agent) in self.agents.values().enumerate() {
            order.push((agent.principal_port, (i as isize, 0)));
        }
        let mut remaining_endpoints: HashMap<_, _> = order.iter().copied().collect();
        let mut slot = self.roots.len();
        let mut wires = Vec::new();
        for (id, endpoint) in order {
            if remaining_endpoints.remove(&id).is_none() {
                continue;
            }
            let other_endpoint = if let Some(peer) = self.chase(id) {
                remaining_endpoints
                    .remove(&peer)
                    .expect("Missing wire endpoint")
            } else {
                slot += 1;
                (-1, slot - 1)
            };
            wires.push([endpoint, other_endpoint]);
        }

        let net = NetDump { agents, wires };
        serde_json::to_writer(writer, &EvaluationDump { net, stats })
    }
}
