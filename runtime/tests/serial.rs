use pts_rk_runtime::serial::SerialMachine;
use serde::Deserialize;
use std::{sync::OnceLock, time::Instant};

const COMPACT: &[u8] = include_bytes!("../../inet/compact.polarized.json.gz");
const TREE: &[u8] = include_bytes!("../../inet/tree.polarized.json.gz");

fn compact() -> &'static SerialMachine {
    static MACHINE: OnceLock<SerialMachine> = OnceLock::new();
    MACHINE.get_or_init(|| SerialMachine::from_gzip(COMPACT).unwrap())
}

#[derive(Deserialize)]
struct Fixture {
    name: String,
    bits: String,
    accept: bool,
}

fn run(name: &str) -> (usize, usize) {
    let examples: Vec<Fixture> =
        serde_json::from_str(include_str!("../../inet/compact-examples.json")).unwrap();
    let fixture = examples.into_iter().find(|f| f.name == name).unwrap();
    let bits: Vec<_> = fixture
        .bits
        .bytes()
        .map(|b| match b {
            b'0' => false,
            b'1' => true,
            _ => panic!("bad fixture bit"),
        })
        .collect();
    let machine = compact();
    let start = Instant::now();
    let (accepted, stats) = machine.check(&bits).unwrap();
    eprintln!(
        "{name} {accepted}, {} interactions, {} rounds, {:?}",
        stats.total_interactions,
        stats.rounds,
        start.elapsed()
    );
    assert_eq!(accepted, fixture.accept);
    (stats.total_interactions, stats.rounds)
}

#[test]
fn short_fixtures() {
    assert_eq!(run("trailing_bit"), (122, 122));
    assert_eq!(run("empty_file"), (4_727_565, 4_726_493));
}

#[test]
fn zero_bits_are_rejected() {
    assert!(!compact().check(&[]).unwrap().0);
    assert!(
        !SerialMachine::from_gzip(TREE)
            .unwrap()
            .check(&[])
            .unwrap()
            .0
    );
}

#[test]
#[ignore = "long compact reduction, run in release mode"]
fn nested_use() {
    assert_eq!(run("nested_use"), (320_619_525, 319_237_599));
}

#[test]
#[ignore = "long compact reduction, run in release mode"]
fn changed_rank() {
    assert_eq!(run("changed_rank"), (320_620_204, 319_241_112));
}

#[test]
fn stuck_nets_are_execution_errors_even_with_a_verdict_at_the_root() {
    use serde_json::json;
    let mut table = json!({
        "format":"pts-rk-inet-polarized-v1",
        "symbols":[
            {"principal_polarity":"Producer","auxiliary_polarities":[]},
            {"principal_polarity":"Producer","auxiliary_polarities":["Consumer"]},
            {"principal_polarity":"Producer","auxiliary_polarities":[]},
            {"principal_polarity":"Producer","auxiliary_polarities":[]},
            {"principal_polarity":"Consumer","auxiliary_polarities":[]}
        ],
        "rules":[],
        "input":{"digits":[1,1],"end":0,
            "controller":{"agents":[],"wires":[[[-1,0],[-1,1]]]}},
        "output":{
            "accept":{"agents":[2],"wires":[[[-1,0],[0,0]]]},
            "reject":{"agents":[3],"wires":[[[-1,0],[0,0]]]}
        }
    });
    let run = |table: &serde_json::Value| {
        let machine = SerialMachine::from_json(&serde_json::to_vec(table).unwrap()).unwrap();
        let err = machine.check(&[]).unwrap_err();
        assert!(err.to_string().contains("stuck net"));
    };
    run(&table);
    table["input"]["controller"] = json!({
        "agents":[2,4],"wires":[[[-1,0],[0,0]],[[1,0],[-1,1]]]
    });
    run(&table);

    table["input"]["controller"]["wires"][1][1] = json!([-1, 2]);
    assert!(SerialMachine::from_json(&serde_json::to_vec(&table).unwrap()).is_err());
}

#[test]
#[ignore = "loads the full unpruned Rocq catalogs, use release mode"]
fn full_catalogs_match_pruned_tables_without_auxiliary_polarities() {
    for (full, pruned) in [("compact", COMPACT), ("tree", TREE)] {
        let path = format!("{}/../inet/{full}.json.gz", env!("CARGO_MANIFEST_DIR"));
        let machine = SerialMachine::from_gzip(std::fs::File::open(path).unwrap()).unwrap();
        let reference = SerialMachine::from_gzip(pruned).unwrap();
        let valid = if full == "compact" {
            "000111000000100000000000"
                .bytes()
                .map(|x| x == b'1')
                .collect::<Vec<_>>()
        } else {
            let words = [48u16, 0, 4, 0, 40, 0, 2, 0, 16, 0, 3, 0, 8, 0, 4, 0];
            words
                .into_iter()
                .flat_map(|w| (0..10).map(move |k| w & (1 << k) != 0))
                .collect()
        };
        for (bits, expected) in [(&valid[..], true), (&[][..], false)] {
            let result = machine.check(bits).unwrap();
            assert_eq!(result.0, expected);
            assert_eq!(result, reference.check(bits).unwrap());
        }
    }
}
