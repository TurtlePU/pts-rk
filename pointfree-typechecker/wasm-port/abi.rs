//! The byte interface shared with the hand-written WebAssembly module.
use hilbert::{check, Kind, Normal};
use std::cell::RefCell;

thread_local! {
    static INPUT: RefCell<Vec<u8>> = RefCell::new(Vec::new());
    static OUTPUT: RefCell<Vec<u8>> = RefCell::new(Vec::new());
}

#[no_mangle]
pub extern "C" fn prepare(len: usize) -> *mut u8 {
    OUTPUT.with(|o| o.borrow_mut().clear());
    INPUT.with(|i| {
        let mut buf = i.borrow_mut();
        buf.resize(len, 0);
        buf.as_mut_ptr()
    })
}

fn emit(term: Normal, out: &mut Vec<u8>) {
    match term {
        Normal::U(digits) => { out.push(0); out.extend(digits); out.push(0); }
        Normal::Head(index, args) => {
            out.resize(out.len() + args.len(), 2);
            out.push(1);
            out.extend((index as u32).to_le_bytes());
            for arg in args { emit(arg, out); }
        }
        Normal::Bind(kind, pair) => {
            out.push(if kind == Kind::Lam { 3 } else { 4 });
            emit(pair.0, out);
            emit(pair.1, out);
        }
    }
}

#[no_mangle]
pub extern "C" fn run() -> *const u8 {
    OUTPUT.with(|o| {
        let mut out = o.borrow_mut();
        out.clear();
        let term = INPUT.with(|i| check(&i.borrow()));
        let Ok(term) = term else { return std::ptr::null() };
        emit(term.normal(), &mut out);
        emit(term.ty(), &mut out);
        out.as_ptr()
    })
}

#[no_mangle]
pub extern "C" fn size() -> usize { OUTPUT.with(|o| o.borrow().len()) }
