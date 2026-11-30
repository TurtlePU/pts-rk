//! Closed pointfree PTSrk. Encode an application as the bytes of its function,
//! then its argument, then 0. A leaf is its one-byte catalogue tag followed
//! by its rank fields. Tags 1, 2–12, 13–19, 20–37 and 38–67 denote U, P, I,
//! K and S in label order. Ranks are big-endian bijective base 255 with a zero
//! terminator. Thus 0, 7 and 256 encode as `[0]`, `[7,0]` and `[1,1,0]`.
//!
//! ```
//! use hilbert::check;
//! let term = check(&[13,0, 1,0, 0, 1,7,0, 0]).unwrap(); // I₀ U₀ U₇
//! assert_eq!(term.normal(), check(&[1,7,0]).unwrap().normal());
//! assert!(term.has_type(&check(&[1,0]).unwrap()));
//! assert!(check(&[1,0, 1,0, 0]).is_err());               // U₀ U₀
//! ```
use std::rc::Rc;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Kind { Lam, Pi }
use Kind::{Lam, Pi};
/// A universe stores its digits. A head is a bound variable with its arguments.
/// Each binder retains its normalized domain and body.
#[derive(Debug, Eq, PartialEq)]
pub enum Normal { U(Vec<u8>), Head(usize, Vec<Normal>), Bind(Kind, Box<(Normal, Normal)>) }

type Code = &'static Rule;
enum Rule { Field(usize), Slot(usize), Call(Code, Code), Bind(Kind, Code, Code), Rho(Code, Code) }
const AXIOMS: &[(usize, Code, Code)] = include!("hilbert.table");

type V = Rc<Value>;
enum Value { Sort(Vec<u8>), Neutral(usize, Vec<V>), Binder(Kind, V, Code, Vec<V>) }
use Value::*;

// A partial application remembers the arguments supplied so far. Opening its
// next binder adds one value. S's final instruction builds (f x) (g x).
fn open(body: Code, saved: &[V], x: V) -> V {
    let mut env = saved.to_vec();
    env.push(x);
    eval(body, &env)
}
fn apply(f: &V, x: V) -> V {
    match &**f {
        Binder(Lam, _, body, env) => open(body, env, x),
        Neutral(i, xs) => {
            let mut args = xs.clone();
            args.push(x);
            Rc::new(Neutral(*i, args))
        }
        _ => unreachable!("only checked functions are applied"),
    }
}
fn eval(code: Code, env: &[V]) -> V {
    let run = |c| eval(c, env);
    match *code {
        Rule::Field(i) => env[i].clone(),
        Rule::Slot(i) => env[env.len() - 1 - i].clone(),
        Rule::Call(f, x) => apply(&run(f), run(x)),
        Rule::Bind(k, a, b) => Rc::new(Binder(k, run(a), b, env.to_vec())),
        Rule::Rho(a, b) => {
            let (a, b) = (run(a), run(b));
            let (Sort(a), Sort(b)) = (&*a, &*b) else { unreachable!("catalogue rank") };
            let mut n = a.clone(); // product rank max(a + 1, b), with carry in base 255
            if let Some(i) = n.iter().rposition(|&d| d < 255) {
                n[i] += 1;
                n[i + 1..].fill(1);
            } else { n = vec![1; n.len() + 1]; }
            Rc::new(Sort(if (n.len(), &n) < (b.len(), b) { b.clone() } else { n }))
        }
    }
}
// Read beneath each binder at a fresh level. A neutral keeps its spine even at
// function type. The result uses indices counting outwards from zero.
fn normal(v: &V, depth: usize) -> Normal {
    match &**v {
        Sort(n) => Normal::U(n.clone()),
        Neutral(i, xs) => Normal::Head(depth - 1 - i, xs.iter().map(|x| normal(x, depth)).collect()),
        Binder(k, a, b, env) => {
            let body = open(b, env, Rc::new(Neutral(depth, vec![])));
            Normal::Bind(*k, Box::new((normal(a, depth), normal(&body, depth + 1))))
        }
    }
}
struct Typed { value: V, ty: V }
impl Typed {
    // For f : Π(A,B) and x : A, open both f and its codomain at the same x.
    fn apply(&self, x: &Typed) -> Result<Typed, &'static str> {
        let Binder(Pi, a, b, env) = &*self.ty else { return Err("expected a product") };
        if normal(a, 0) != normal(&x.ty, 0) { return Err("argument type mismatch"); }
        Ok(Typed { value: apply(&self.value, x.value.clone()), ty: open(b, env, x.value.clone()) })
    }
}
/// A closed, checked term owns its binary encoding.
pub struct Term { bytes: Vec<u8>, typed: Typed }
impl Term {
    pub fn as_bytes(&self) -> &[u8] { &self.bytes }
    pub fn normal(&self) -> Normal { normal(&self.typed.value, 0) }
    pub fn ty(&self) -> Normal { normal(&self.typed.ty, 0) }
    pub fn has_type(&self, a: &Term) -> bool { matches!(*a.typed.ty, Sort(_)) && self.ty() == a.normal() }
    pub fn apply(&self, x: &Term) -> Result<Term, &'static str> {
        let typed = self.typed.apply(&x.typed)?;
        let bytes = [self.as_bytes(), x.as_bytes(), &[0]].concat();
        Ok(Term { bytes, typed })
    }
}
/// Decode exactly one closed term. Every stack entry has already passed checking.
pub fn check(input: &[u8]) -> Result<Term, &'static str> {
    let mut bytes = input;
    let mut stack: Vec<Typed> = Vec::new();
    while let Some((&tag, rest)) = bytes.split_first() {
        bytes = rest;
        let entry = if tag == 0 {
            let x = stack.pop().ok_or("missing argument")?;
            let f = stack.pop().ok_or("missing function")?;
            f.apply(&x)?
        } else {
            let &(fields, m, t) = AXIOMS.get(usize::from(tag) - 1).ok_or("unknown tag")?;
            let mut env = vec![Rc::new(Sort(vec![]))]; // field 0 is the constant U₀
            for _ in 0..fields {
                let n = bytes.iter().position(|&d| d == 0).ok_or("unterminated rank")?;
                env.push(Rc::new(Sort(bytes[..n].to_vec())));
                bytes = &bytes[n + 1..];
            }
            Typed { value: eval(m, &env), ty: eval(t, &env) }
        };
        stack.push(entry);
    }
    if stack.len() != 1 { return Err("expected exactly one term"); }
    Ok(Term { bytes: input.to_vec(), typed: stack.pop().unwrap() })
}
