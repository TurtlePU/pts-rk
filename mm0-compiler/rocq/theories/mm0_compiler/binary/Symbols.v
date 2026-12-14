From Stdlib Require Import Lists.List NArith.NArith.
From PTSrk.Combinatory Require Import MM0FiniteSignature MM0FiniteAxioms.
Import ListNotations MM0FiniteSignature MM0FiniteAxioms.
Local Open Scope N_scope.

Inductive meaning := object (e : Expr) | judgment (a : Atom).

Definition predicate (id : N) :=
  match id with
  | 19 => Some PLe | 20 => Some PLt | 21 => Some PMax | 22 => Some PLift
  | 23 => Some PSub | 24 => Some PRed | 31 => Some PStel | 32 => Some PPrefix
  | 33 => Some PForm | 34 => Some PAx | 35 => Some PH | _ => None end.

Definition inputs (id : N) : list Sort :=
  match predicate id with Some p => predicate_inputs p | None =>
  match id with
  | 1 | 2 | 3 | 25 | 26 => [NAT]
  | 4 | 5 | 6 => [TM;TM] | 8 => [TM;NAT;TEL]
  | 27 | 28 | 29 => [NAT;NAT] | 30 => [NAT;NAT;NAT;NAT;NAT;NAT]
  | _ => [] end end.

Definition make (id : N) (args : list Expr) : option meaning :=
    match predicate id with Some p => Some (judgment (p,args)) | None =>
      option_map object
        (match id,args with
         | 0,[] => Some EZ | 1,[x] => Some (ES x) | 2,[x] => Some (EU x)
         | 3,[x] => Some (EV x) | 4,[x;y] => Some (EApp x y)
         | 5,[x;y] => Some (EPi x y) | 6,[x;y] => Some (ELam x y)
         | 7,[] => Some ENil | 8,[x;y;z] => Some (ECons x y z)
         | 9,[] => Some one | 10,[] => Some two | 11,[] => Some three
         | 12,[] => Some four | 13,[] => Some six | 14,[] => Some v0
         | 15,[] => Some v1 | 16,[] => Some v2 | 17,[] => Some v3
         | 18,[] => Some v4 | 25,[a] => Some (t1 a) | 26,[a] => Some (ti a)
         | 27,[a;b] => Some (tk a b) | 28,[a;b] => Some (tp a b)
         | 29,[a;b] => Some (tpx a b) | 30,[a;b;c;q;r;t] => Some (ts a b c q r t)
         | _,_ => None end)
    end.

Definition expansion id args :=
  if arguments_sorted [] args (inputs id) then make id args else None.
