use crate::{GraphTemplate, InteractionNet, InteractionSystem, SymbolId};
use anyhow::{Context, Result, ensure};
use flate2::read::GzDecoder;
use std::io::Read;

#[derive(Debug, Default, PartialEq, Eq)]
pub struct SerialStats {
    pub total_interactions: usize,
    pub rounds: usize,
}

pub struct SerialMachine {
    pub(crate) system: InteractionSystem,
    pub(crate) digits: [SymbolId; 2],
    pub(crate) end: SymbolId,
    pub(crate) controller: GraphTemplate,
    pub(crate) accept: SymbolId,
    pub(crate) reject: SymbolId,
}

impl SerialMachine {
    pub fn from_compact_table() -> Result<Self> {
        Self::from_gzip(&include_bytes!("../../inet/generated/compact_machine.json.gz")[..])
    }

    pub fn from_tree_table() -> Result<Self> {
        Self::from_gzip(&include_bytes!("../../inet/generated/tree_machine.json.gz")[..])
    }

    pub fn from_gzip(reader: impl Read) -> Result<Self> {
        let mut json = Vec::new();
        GzDecoder::new(reader).read_to_end(&mut json)?;
        Self::from_json(&json)
    }

    pub fn check(&self, bits: &[bool]) -> Result<(bool, SerialStats)> {
        let mut net = InteractionNet::for_system(&self.system);
        let root = net.add_root();
        let end = net.add_agent(self.end);
        let mut head = net.agents[end].principal_port;
        for &bit in bits.iter().rev() {
            let digit = net.add_agent(self.digits[bit as usize]);
            net.connect(net.agents[digit].auxiliary_ports[0], head);
            head = net.agents[digit].principal_port;
        }
        net.instantiate(&self.controller, |_, slot| Some([root, head][slot]));

        let mut stats = SerialStats::default();
        loop {
            let count = net.reduce_round();
            if count == 0 {
                break;
            }
            stats.rounds += 1;
            stats.total_interactions += count;
        }
        let result = net.chase(root).context("disconnected output")?;
        let owner = net.ports[result].owner.context("output has no agent")?;
        let symbol = net.agents[owner].symbol;
        ensure!(
            net.agents.len() == 1
                && net.ports.len() == 2
                && net.agents[owner].principal_port == result
                && (symbol == self.accept || symbol == self.reject),
            "stuck net after {} interactions ({} agents, output tag {})",
            stats.total_interactions,
            net.agents.len(),
            symbol.0
        );
        Ok((symbol == self.accept, stats))
    }
}
