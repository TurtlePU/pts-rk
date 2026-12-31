use serde::Deserialize;

pub fn rocq_example(name: &str) -> (Vec<bool>, bool) {
    #[derive(Deserialize)]
    struct Example {
        name: String,
        bits: String,
        accept: bool,
    }
    let examples: Vec<Example> = serde_json::from_str(include_str!(
        "../../../inet/generated/compact-examples.json"
    ))
    .unwrap();
    let example = examples.into_iter().find(|e| e.name == name).unwrap();
    let bits = example
        .bits
        .bytes()
        .map(|b| match b {
            b'0' => false,
            b'1' => true,
            _ => panic!("invalid fixture bit"),
        })
        .collect();
    (bits, example.accept)
}

pub fn xpr_file(body: &[u8]) -> Vec<u8> {
    [b"Explicit PTSrk Proof Certificate v7\n", body].concat()
}

pub fn cast_file(mark: u8) -> Vec<u8> {
    #[rustfmt::skip]
    let body = [
        1, 0,0, 0,0, 1,0, 3,0,0, 0,0, 2,0,0,0,0, 6,
        0,0, 0, 2,3,0,0,1,0,0,0, 1,mark,0,0, 0,
        8, 2,3,0,0,1,0,0,0,
    ];
    xpr_file(&body)
}
