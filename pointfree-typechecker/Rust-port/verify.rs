use hilbert::{check, Kind, Normal};

// Assemble the public wire format independently of the decoder.
fn atom(tag: u8, fields: &[usize]) -> Vec<u8> {
    let mut bytes = vec![tag];
    for &field in fields {
        let mut n = field;
        let start = bytes.len();
        while n > 0 {
            bytes.push(((n - 1) % 255 + 1) as u8);
            n = (n - 1) / 255;
        }
        bytes[start..].reverse();
        bytes.push(0);
    }
    bytes
}
#[cfg(test)]
fn call(mut f: Vec<u8>, args: &[Vec<u8>]) -> Vec<u8> {
    for x in args { f.extend(x); f.push(0); }
    f
}

#[test]
fn dependent_products_and_conversion() {
    let u = atom(1, &[0]);
    let id = call(atom(13, &[0]), &[u.clone()]);
    let bottom = call(atom(2, &[0,0]), &[u.clone(), id.clone()]);
    let var = Normal::Head(0, vec![]);
    assert_eq!(check(&bottom).unwrap().normal(), Normal::Bind(Kind::Pi, Box::new((Normal::U(vec![]), var))));
    assert!(check(&bottom).unwrap().has_type(&check(&atom(1, &[1])).unwrap()));
    // I₀ U₇ has a classifier that depends on its actual argument.
    let id7 = check(&call(atom(13, &[0]), &[atom(1, &[7])])).unwrap();
    assert!(id7.has_type(&check(&atom(6, &[7,7])).unwrap()));
    assert!(!id7.has_type(&check(&atom(6, &[0,0])).unwrap()));
    // The expected product computes under its binder.
    let constant = atom(5, &[0,0]);
    let lifted = call(atom(7, &[0,0]), &[u.clone(), constant]);
    let domain = call(atom(2, &[0,0]), &[u, lifted]);
    let higher_id = call(atom(13, &[1]), &[domain, id.clone()]);
    assert_eq!(check(&higher_id).unwrap().normal(), check(&id).unwrap().normal());
}

#[test]
fn strong_beta_and_eta_boundary() {
    let u = atom(1, &[0]);
    let id = call(atom(13, &[0]), &[u.clone()]);
    let expose = call(atom(7, &[0,0]), &[u]);
    let eta_id = call(expose.clone(), &[id.clone()]);
    assert_eq!(check(&eta_id).unwrap().normal(), check(&id).unwrap().normal());
    // λg.λx.g x and λg.g have the same type and distinct beta normal forms.
    let short = call(atom(13, &[1]), &[atom(6, &[0,0])]);
    let (f, g) = (check(&expose).unwrap(), check(&short).unwrap());
    assert_eq!(f.ty(), g.ty());
    assert_ne!(f.normal(), g.normal());
    assert!(!f.has_type(&g));
    assert_ne!(check(&call(atom(13, &[0]), &[atom(1, &[7])])).unwrap().normal(),
               check(&call(atom(13, &[0]), &[atom(1, &[8])])).unwrap().normal());
}

#[test]
fn s_and_k_compute() {
    let u = atom(1, &[0]);
    let id = call(atom(13, &[0]), &[u.clone()]);
    let k = atom(20, &[0,0]);
    let first = call(k, &[u.clone(), u.clone()]);
    let second = call(atom(20, &[1,0]), &[atom(6, &[0,0]), u.clone(), id]);
    let g = atom(5, &[0,7]);
    for (f, answer) in [(first, 9), (second, 7)] {
        let s = call(atom(38, &[0,0,0]), &[u.clone(), atom(5, &[0,0]), atom(33, &[0,0,0]),
                                         f, g.clone(), atom(1, &[9])]);
        let actual = check(&s).unwrap();
        assert_eq!(actual.normal(), check(&atom(1, &[answer])).unwrap().normal());
        assert!(actual.has_type(&check(&u).unwrap()));
    }
}

#[test]
fn s_instantiates_both_indices_of_its_result() {
    // With f = K₀₀, C x y = Π z:x.Π w:y.x. Here g x = U₇ and x = U₃.
    let s = call(atom(38, &[0,0,1]), &[atom(1, &[0]), atom(5, &[0,0]), atom(23, &[0,0]),
                                      atom(20, &[0,0]), atom(5, &[0,7]), atom(1, &[3])]);
    let k = call(atom(20, &[0,0]), &[atom(1, &[3]), atom(1, &[7])]);
    let (s, k) = (check(&s).unwrap(), check(&k).unwrap());
    assert_eq!((s.normal(), s.ty()), (k.normal(), k.ty()));
    let z = check(&atom(14, &[2])).unwrap();
    let w = check(&atom(14, &[6])).unwrap();
    assert!(s.apply(&w).is_err());
    assert_eq!(s.apply(&z).unwrap().apply(&w).unwrap().normal(), z.normal());
}

#[test]
fn malformed_and_ill_typed() {
    for bytes in [&[][..], &[0], &[1], &[68], &[1,255], &[2,0], &[1,0,0], &[1,0,1,0],
                  &[1,0,1,0,0], &[13,1,1,0,0,0]] {
        assert!(check(bytes).is_err(), "{bytes:?}");
    }
    let discarded = call(atom(20, &[0,0]), &[atom(1, &[0]), atom(1, &[7]), atom(1, &[4]), atom(1, &[0])]);
    assert!(check(&discarded).is_err());
}

#[test]
fn rank_carry_and_maximum() {
    for r in [0, 1, 254, 255, 256, 510, 65279, 65280] {
        let expected = check(&atom(1, &[r+1])).unwrap();
        assert!(check(&atom(14, &[r])).unwrap().has_type(&expected));
        assert!(check(&atom(21, &[0,r])).unwrap().has_type(&expected));
    }
    let mut large = vec![14]; // I2_a : U_(a+1)
    large.extend([255; 40]); large.push(0);
    assert_eq!(check(&large).unwrap().ty(), Normal::U(vec![1; 41]));
}

#[test]
fn checked_application_writes_postfix() {
    let (id, u, x) = (atom(13, &[0]), atom(1, &[0]), atom(1, &[256]));
    let applied = check(&id).unwrap().apply(&check(&u).unwrap()).unwrap()
        .apply(&check(&x).unwrap()).unwrap();
    assert_eq!(applied.as_bytes(), call(id, &[u, x]));
    assert_eq!(applied.normal(), check(applied.as_bytes()).unwrap().normal());
}

// Emit the Rust results as original PTS syntax. Rocq compares them by computation
// to the subjects and declared types in its own four catalogues.
fn rocq(t: Normal) -> String {
    match t {
        Normal::U(ds) => format!("(𝓤 {})", ds.iter().fold(0usize, |n,d| 255*n+usize::from(*d))),
        Normal::Head(i, args) => {
            let index = (0..i).fold(String::from("fzero"), |x,_| format!("(fsucc {x})"));
            args.into_iter().fold(format!("(var {index})"), |f,x| format!("(app {f} {})", rocq(x)))
        }
        Normal::Bind(k, p) => {
            let op = if k == Kind::Lam { "lam" } else { "Π" };
            format!("({op} {} {})", rocq(p.0), rocq(p.1))
        }
    }
}
fn main() {
    println!("From PTSrk Require Import Syntax.\nFrom PTSrk.Combinatory Require Import ProductCatalogue IdentityCatalogue ConstantCatalogue SubstitutionCatalogue CatalogueHilbert.");
    for ranks in [[0,0,0,0], [1,2,3,4], [8,2,1,5], [1,8,2,5], [1,2,8,5], [8,8,8,8]] {
        for (kind, family, count, base) in [("Product","P",11,2), ("Identity","I",7,13),
                                            ("Constant","K",18,20), ("Substitution","S",30,38)] {
            for i in 1..=count {
                let arity = match (family, i) {
                    ("P",1|4|5|6) => 2, ("P",_) => 3, ("I",1..=4) => 1, ("I",_) => 2,
                    ("K",1..=6) => 2, ("K",_) => 3, ("S",1..=8) => 3, ("S",_) => 4,
                    _ => unreachable!(),
                };
                let bytes = atom(base+i-1, &ranks[..arity]);
                let actual = check(&bytes).unwrap();
                assert_eq!(actual.as_bytes(), bytes);
                let constructor = if family == "S" { format!("{kind}Catalogue.make {kind}Catalogue.S{i}") }
                                  else { format!("{kind}Catalogue.{family}{i}") };
                let fields = if family == "S" { &ranks[..] } else { &ranks[..arity] };
                let params = fields.iter().map(usize::to_string).collect::<Vec<_>>().join(" ");
                let label = format!("(CatalogueHilbert.{kind} ({constructor} {params}))");
                println!("Goal CatalogueHilbert.subject {label} = {} /\\ CatalogueHilbert.declared_type {label} = {}.",
                         rocq(actual.normal()), rocq(actual.ty()));
                println!("Proof. split; vm_compute; reflexivity. Qed.");
            }
        }
    }
}
