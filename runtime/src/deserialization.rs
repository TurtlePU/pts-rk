use crate::{
    GraphTemplate, InteractionSystem, SymbolId, TemplatePort, TemplateWire, serial::SerialMachine,
};
use anyhow::{Result, ensure};
use serde::{Deserialize, Deserializer, de::Error};

#[derive(Deserialize)]
struct Symbol {
    arity: usize,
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

fn build_system(symbols: Vec<Symbol>, rules: Vec<RuleDefinition>) -> Result<InteractionSystem> {
    let mut system = InteractionSystem::default();
    for symbol in symbols {
        system.add_symbol(symbol.arity);
    }
    for rule in rules {
        let graph = GraphTemplate {
            agents: rule.agents,
            wires: rule.wires,
        };
        system
            .add_rule(rule.pair[0], rule.pair[1], graph)
            .map_err(anyhow::Error::msg)?;
    }
    Ok(system)
}

impl<'de> Deserialize<'de> for InteractionSystem {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        struct NoHeader {}
        let def = SystemDefinition::<NoHeader>::deserialize(deserializer)?;
        build_system(def.symbols, def.rules).map_err(D::Error::custom)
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
        ensure!(format == "pts-rk-inet-v1", "unsupported table format");
        let system = build_system(def.symbols, def.rules)?;
        let check_symbol = |id: SymbolId, arity| -> Result<()> {
            ensure!(
                system.arity(id) == Ok(arity),
                "invalid interface symbol {}",
                id.0
            );
            Ok(())
        };
        ensure!(
            input.digits[0] != input.digits[1],
            "indistinguishable digits"
        );
        for digit in input.digits {
            check_symbol(digit, 1)?;
        }
        check_symbol(input.end, 0)?;
        let verdict = |graph: &GraphTemplate| -> Result<SymbolId> {
            let wire = [BoundarySlot(0), PrincipalPort(0)];
            ensure!(
                graph.agents.len() == 1
                    && (graph.wires == [wire] || graph.wires == [[wire[1], wire[0]]]),
                "expected one verdict agent connected to the root"
            );
            check_symbol(graph.agents[0], 0)?;
            Ok(graph.agents[0])
        };
        let accept = verdict(&output.accept)?;
        let reject = verdict(&output.reject)?;
        ensure!(accept != reject, "indistinguishable verdicts");
        let Input {
            digits,
            end,
            controller,
        } = input;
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
            "symbols": [{"arity": 1}, {"arity": 1}],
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
            serde_json::from_str(input).expect("The system should accept the rule");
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
            "symbols": [{"arity": 1}, {"arity": 1}],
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
        input["rules"][0]["wires"][0] = json!([[-1, 0], [-1, 1]]);
        assert!(serde_json::from_value::<InteractionSystem>(input.clone()).is_ok());
        for wire in [
            json!([[-1, 0], [-1, 0]]),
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
