From Stdlib Require Import Lists.List NArith.NArith.
From PTSrk.Combinatory Require Import MM0FiniteSignature MM0FiniteAxioms MM0GuardedSyntaxAlgebra.
From PTSrk.MM0Compiler.Reader Require Ground.
From PTSrk.MM0Compiler.Binary Require Import Symbols Program Unification.
Import ListNotations MM0FiniteSignature MM0FiniteAxioms.
Local Open Scope N_scope.
Local Open Scope bool_scope.

(** Each Term allocation gets its own pointer. Ref preserves that pointer even
    when two separately allocated terms expand to the same syntax. *)

Inductive item := expr (p : nat) | proof (i p : nat) | obligation (p : nat)
                 | equality (p q : nat).
Record state := State { stack : list item; heap : list item; nodes : list node;
                        rows : list Ground.call; results : list Atom }.
Definition initial := State [] [] [] [] [].

Definition bind {X Y} (x : option X) (f : X -> option Y) :=
  match x with Some a => f a | None => None end.
Local Notation "'do' x <- a ; b" := (bind a (fun x => b))
  (at level 200, x name, a at level 100, b at level 200).

Definition object_at ns p :=
  match nth_error ns p with Some (Node _ _ (object e)) => Some e | _ => None end.
Definition atom_at ns p :=
  match nth_error ns p with Some (Node _ _ (judgment a)) => Some a | _ => None end.
Definition ptr x := match x with expr p => Some p | _ => None end.
Definition witness x := match x with proof i p => Some (i,p) | _ => None end.

Fixpoint objects ns ps := match ps with
  | [] => Some [] | p :: more => do e <- object_at ns p; do es <- objects ns more; Some (e::es) end.

(** Pop a declaration's arguments, returning them in declaration order. *)
Fixpoint pop_args {X} (f : item -> option X) (n : nat) st (acc : list X) :=
  match n,st with
  | O,_ => Some (acc,st)
  | S k,x::xs => do v <- f x; pop_args f k xs (v::acc)
  | _,_ => None end.

Definition put (save : bool) x st hp ns cs prior :=
  Some (State (x::st) (if save then hp ++ [x] else hp) ns cs prior).

Definition build_term saved id s :=
  do args <- pop_args ptr (length (inputs id)) (stack s) [];
  let '(ps,st) := args in do es <- objects (nodes s) ps;
  do val <- expansion id es;
  put saved (expr (length (nodes s))) st (heap s)
      (nodes s ++ [Node id ps val]) (rows s) (results s).

Definition theorem_call saved id s :=
  match stack s with
  | expr p :: st =>
    do a <- atom_at (nodes s) p;
    do name <- nth_error all_axioms (N.to_nat id);
    let r := axiom_rule name in
    do args <- pop_args ptr (length (variables r)) st [];
    let '(ps,rest) := args in do es <- objects (nodes s) ps;
    do hyps <- pop_args witness (length (premises r)) rest [];
    let '(hs,t) := hyps in let c := Ground.Call (N.to_nat id) es (map fst hs) in
    if Unification.check false (N.to_nat id) (nodes s) ps p (map snd hs) then
    let i := length (rows s) in do result <- Ground.step i (results s) c;
    if Ground.atom_eq result a then
      put saved (proof i p) t (heap s) (nodes s) (c :: rows s) (a :: results s)
    else None else None
  | _ => None end.

Definition same_value p q :=
  match p,q with
  | object x,object y => if MM0GuardedSyntaxAlgebra.expr_eq_dec x y then true else false
  | judgment a,judgment b => if Ground.atom_eq a b then true else false
  | _,_ => false end.

Fixpoint congruences (xs ys : list nat) tail :=
  match xs,ys with
  | [],[] => Some tail
  | p::ps,q::qs => do rest <- congruences ps qs tail; Some (obligation p :: expr q :: rest)
  | _,_ => None end.

Definition execute (cmd : instruction) s : option state :=
  let '(op,arg) := cmd in let st := stack s in let hp := heap s in let ns := nodes s in
  let resume := fun t h => Some (State t h ns (rows s) (results s)) in
  match op with
  | 16 | 17 => build_term (op =? 17) arg s
  | 20 | 21 => theorem_call (op =? 21) arg s
  | 18 => do x <- nth_error hp (N.to_nat arg);
    match x,st with
    | equality p q,obligation a :: expr b :: rest =>
        if Nat.eqb p a && Nat.eqb q b then resume rest hp else None
    | equality _ _,_ => None | _,_ => resume (x::st) hp end
  | 31 => match st with (expr _ as x):: _ | (proof _ _ as x):: _ => resume st (hp++[x])
                        | _ => None end
  | 23 => match st with
    | proof i right_ptr :: expr left_ptr :: rest =>
      do a <- atom_at ns left_ptr; do b <- atom_at ns right_ptr;
      if Ground.atom_eq a b then
        resume (obligation left_ptr :: expr right_ptr :: proof i left_ptr :: rest) hp
      else None
    | _ => None end
  | 27 => match st with expr expansion_ptr :: obligation p :: expr q :: rest =>
    do n <- nth_error ns p; do expanded <- nth_error ns expansion_ptr;
    let id := symbol n in
    if (((9 <=? id) && (id <=? 18)) || ((25 <=? id) && (id <=? 30))) &&
       same_value (value n) (value expanded) &&
       Unification.check true (N.to_nat id) ns (children n) expansion_ptr []
    then resume (obligation expansion_ptr :: expr q :: rest) hp else None
    | _ => None end
  | 30 => match st with equality p q :: rest => resume rest (hp ++ [equality p q])
                        | _ => None end
  | _ => match st with obligation p :: expr q :: rest =>
    match op with
    | 24 => if Nat.eqb p q then resume rest hp else None
    | 25 => resume (obligation q :: expr p :: rest) hp
    | 26 => do x <- nth_error ns p; do y <- nth_error ns q;
            if symbol x =? symbol y then
              do t <- congruences (children x) (children y) rest; resume t hp else None
    | 28 => resume (obligation p :: expr q :: equality p q :: rest) hp
    | _ => None end
    | _ => None end
  end.

Fixpoint run (ops : list instruction) s :=
  match ops with [] => Some s | i::more => do next <- execute i s; run more next end.

Definition certificate (claimed : Atom) ops :=
  do s <- run ops initial;
  match stack s with
  | [proof root p] => do a <- atom_at (nodes s) p; if Ground.atom_eq claimed a
      then Some (Ground.Certificate (selected_rules all_axioms) claimed (rev (rows s)) root)
      else None
  | _ => None end.

Lemma certificate_header j ops c : certificate j ops = Some c ->
  Ground.schemas c = selected_rules all_axioms /\ Ground.claim c = j.
Proof.
  unfold certificate. destruct (run ops initial) as [s|]; cbn [bind]; try discriminate.
  destruct (stack s) as [|i rest]; [discriminate|].
  destruct i; try discriminate. destruct rest; [|discriminate].
  destruct (atom_at _ _) as [a|]; cbn [bind]; try discriminate.
  destruct (Ground.atom_eq j a); intros [= <-]; auto.
Qed.
