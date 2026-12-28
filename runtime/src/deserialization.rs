use crate::{
    GraphTemplate, InteractionSystem, SymbolId, TemplatePort, TemplateWire, serial::SerialMachine,
};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Deserializer, de::Error};

#[derive(Clone, Copy, PartialEq, Eq, Deserialize)]
enum Polarity {
    Producer,
    Consumer,
}

use Polarity::{Consumer, Producer};

#[derive(Deserialize)]
#[serde(untagged, deny_unknown_fields)]
enum Symbol {
    Plain {
        arity: usize,
        positive: Option<bool>,
    },
    Legacy {
        principal_polarity: Polarity,
        auxiliary_polarities: Vec<Polarity>,
    },
}

impl Symbol {
    fn arity(&self) -> usize {
        match self {
            Self::Plain { arity, .. } => *arity,
            Self::Legacy {
                auxiliary_polarities,
                ..
            } => auxiliary_polarities.len(),
        }
    }

    fn principal(&self) -> Option<Polarity> {
        match self {
            Self::Plain { positive, .. } => positive.map(|b| if b { Producer } else { Consumer }),
            Self::Legacy {
                principal_polarity, ..
            } => Some(*principal_polarity),
        }
    }

    fn auxiliary(&self) -> &[Polarity] {
        match self {
            Self::Plain { .. } => &[],
            Self::Legacy {
                auxiliary_polarities,
                ..
            } => auxiliary_polarities,
        }
    }
}

#[derive(Deserialize)]
struct SystemDefinition<H> {
    symbols: Vec<Symbol>,
    rules: Vec<RuleDefinition>,
    #[serde(flatten)]
    header: H,
}

#[derive(Deserialize)]
struct RuleDefinition {
    pair: [SymbolId; 2],
    agents: Vec<SymbolId>,
    wires: Vec<TemplateWire>,
}

impl<'de> Deserialize<'de> for TemplatePort {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let (agent, port) = <(isize, usize)>::deserialize(deserializer)?;
        if agent == -1 {
            return Ok(Self::BoundarySlot(port));
        }
        let index = usize::try_from(agent)
            .map_err(|_| D::Error::custom("The agent index must be -1 or a nonnegative integer"))?;
        match port {
            0 => Ok(Self::PrincipalPort(index)),
            _ => Ok(Self::AuxiliaryPort(index, port - 1)),
        }
    }
}

fn symbol(symbols: &[Symbol], id: SymbolId) -> Result<&Symbol> {
    symbols.get(id.0).context("Unknown symbol")
}

fn check_legacy_wires(
    symbols: &[Symbol],
    graph: &GraphTemplate,
    boundary: impl Fn(usize) -> Option<Polarity>,
) -> Result<()> {
    let endpoint = |port| match port {
        TemplatePort::PrincipalPort(i) => symbols.get(graph.agents.get(i)?.0)?.principal(),
        TemplatePort::AuxiliaryPort(i, j) => symbols
            .get(graph.agents.get(i)?.0)?
            .auxiliary()
            .get(j)
            .copied(),
        TemplatePort::BoundarySlot(i) => boundary(i),
    };
    for &[a, b] in &graph.wires {
        ensure!(
            endpoint(a) == Some(Consumer) && endpoint(b) == Some(Producer),
            "Invalid or incorrectly polarized endpoint"
        );
    }
    Ok(())
}

fn build_system(symbols: &[Symbol], rules: Vec<RuleDefinition>) -> Result<InteractionSystem> {
    let legacy = matches!(symbols.first(), Some(Symbol::Legacy { .. }));
    let mut system = InteractionSystem::default();
    for s in symbols {
        ensure!(
            matches!(s, Symbol::Legacy { .. }) == legacy,
            "Mixed symbol formats"
        );
        system.add_symbol(s.arity());
    }
    for rule in rules {
        let [left, right] = rule.pair;
        let a = symbol(symbols, left)?;
        let b = symbol(symbols, right)?;
        ensure!(
            a.principal() != Some(Consumer) && b.principal() != Some(Producer),
            "Incorrect principal order in rule"
        );
        let graph = GraphTemplate {
            agents: rule.agents,
            wires: rule.wires,
        };
        if legacy {
            check_legacy_wires(symbols, &graph, |i| {
                let old = if i < a.arity() {
                    a.auxiliary()[i]
                } else {
                    *b.auxiliary().get(i - a.arity())?
                };
                Some(if old == Producer { Consumer } else { Producer })
            })?;
        }
        system
            .add_rule(left, right, graph)
            .map_err(anyhow::Error::msg)?;
    }
    Ok(system)
}

impl<'de> Deserialize<'de> for InteractionSystem {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        struct Empty {}
        let def = SystemDefinition::<Empty>::deserialize(deserializer)?;
        build_system(&def.symbols, def.rules).map_err(D::Error::custom)
    }
}

#[derive(Deserialize)]
struct Input {
    digits: [SymbolId; 2],
    end: SymbolId,
    controller: GraphTemplate,
}

#[derive(Deserialize)]
struct Output {
    accept: GraphTemplate,
    reject: GraphTemplate,
}

#[derive(Deserialize)]
struct Interface {
    format: String,
    input: Input,
    output: Output,
}

impl SerialMachine {
    pub fn from_json(json: &[u8]) -> Result<Self> {
        use TemplatePort::{BoundarySlot, PrincipalPort};
        let def: SystemDefinition<Interface> = serde_json::from_slice(json)?;
        let Interface {
            format,
            input,
            output,
        } = def.header;
        let legacy = match format.as_str() {
            "pts-rk-inet-v1" => false,
            "pts-rk-inet-polarized-v1" => true,
            _ => anyhow::bail!("unsupported table format"),
        };
        let check_symbol = |id: SymbolId, arity| -> Result<()> {
            let s = symbol(&def.symbols, id)?;
            ensure!(
                matches!(s, Symbol::Legacy { .. }) == legacy
                    && s.principal() != Some(Consumer)
                    && s.arity() == arity
                    && s.auxiliary().iter().all(|&p| p == Consumer),
                "invalid interface symbol {}",
                id.0
            );
            Ok(())
        };
        for digit in input.digits {
            check_symbol(digit, 1)?;
        }
        check_symbol(input.end, 0)?;
        let verdict = |graph: &GraphTemplate| -> Result<SymbolId> {
            let wire = [BoundarySlot(0), PrincipalPort(0)];
            ensure!(
                graph.agents.len() == 1
                    && (graph.wires == [wire] || (!legacy && graph.wires == [[wire[1], wire[0]]])),
                "expected one verdict agent connected to the root"
            );
            check_symbol(graph.agents[0], 0)?;
            Ok(graph.agents[0])
        };
        let accept = verdict(&output.accept)?;
        let reject = verdict(&output.reject)?;
        ensure!(accept != reject, "indistinguishable verdicts");
        if legacy {
            check_legacy_wires(&def.symbols, &input.controller, |i| {
                [Consumer, Producer].get(i).copied()
            })?;
        }
        let Input {
            digits,
            end,
            controller,
        } = input;
        let system = build_system(&def.symbols, def.rules)?;
        system
            .validate_graph(&controller, 2)
            .map_err(anyhow::Error::msg)?;
        Ok(Self {
            system,
            digits,
            end,
            controller,
            accept,
            reject,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use TemplatePort::{AuxiliaryPort, BoundarySlot, PrincipalPort};
    use serde_json::json;

    #[test]
    fn decodes_symbol_and_port_indices() {
        let input = r#"{
            "symbols": [
                {
                    "principal_polarity": "Producer",
                    "auxiliary_polarities": ["Consumer"]
                },
                {
                    "principal_polarity": "Consumer",
                    "auxiliary_polarities": ["Producer"]
                }
            ],
            "rules": [
                {
                    "pair": [0, 1],
                    "agents": [1, 0],
                    "wires": [
                        [[0, 0], [1, 0]],
                        [[1, 1], [-1, 0]],
                        [[-1, 1], [0, 1]]
                    ]
                }
            ]
        }"#;
        let system: InteractionSystem =
            serde_json::from_str(input).expect("The system should accept the polarized rule");
        let rule = &system.rules[&(SymbolId(0), SymbolId(1))];
        assert_eq!(rule.agents, [SymbolId(1), SymbolId(0)]);
        assert_eq!(rule.wires[0][0], PrincipalPort(0));
        assert_eq!(rule.wires[0][1], PrincipalPort(1));
        assert_eq!(rule.wires[1][0], AuxiliaryPort(1, 0));
        assert_eq!(rule.wires[1][1], BoundarySlot(0));
        assert_eq!(rule.wires[2][0], BoundarySlot(1));
        assert_eq!(rule.wires[2][1], AuxiliaryPort(0, 0));
    }

    #[test]
    fn checks_forwarding_rules_during_deserialization() {
        let mut input = json!({
            "symbols": [
                {
                    "principal_polarity": "Producer",
                    "auxiliary_polarities": ["Consumer"]
                },
                {
                    "principal_polarity": "Consumer",
                    "auxiliary_polarities": ["Producer"]
                }
            ],
            "rules": [
                {
                    "pair": [0, 1],
                    "agents": [],
                    "wires": [
                        [[-1, 1], [-1, 0]]
                    ]
                }
            ]
        });
        assert!(serde_json::from_value::<InteractionSystem>(input.clone()).is_ok());
        for wire in [
            json!([[-1, 0], [-1, 1]]),
            json!([[-1, 2], [-1, 0]]),
            json!([[-2, 1], [-1, 0]]),
            json!([[-1, 1], [-1, -1]]),
            json!([[-1, 1]]),
        ] {
            input["rules"][0]["wires"][0] = wire;
            assert!(serde_json::from_value::<InteractionSystem>(input.clone()).is_err());
        }
    }
}
