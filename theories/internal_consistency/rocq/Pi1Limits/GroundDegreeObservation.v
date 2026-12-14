(** Explicit instantiation of all eight data and twenty-three law fields of
    the functional interpretation. The encodings here are raw annotated PTS
    terms. Only branch selection and table indexing take place in Gallina. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural
 DirectRFiniteTables DirectRBinaryTables DirectRRelationTables DirectRFiniteLawElimination.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFiniteData.
Import ListNotations Codes FiniteTables BinaryTables RelationTables.

Inductive expr :=
| closed (t : closed_term) | name (i : nat)
| call (f x : expr) | lambda (i : nat) (A body : expr)
| arrow (A B : expr).

Fixpoint scoped {n} (env : nat -> Term nat n) t : Term nat n :=
 match t with
 | closed x => lift_closed x | name i => env i
 | call f x => app (scoped env f) (scoped env x)
 | lambda i A body => lam (scoped env A)
     (scoped (fun j => if Nat.eqb j i then V0 else shift (env j)) body)
 | arrow A B => Arrow (scoped env A) (scoped env B)
 end.
Definition finish := @scoped 0 (fun _=>Bottom).
Definition spine := fold_left call.
Definition bottom := closed Bottom.
Definition negate A := arrow A bottom.
Definition carrier q := closed (@Structural.selector_type q 0).
Definition at_point q i := closed (point q i).
Definition data q i := closed (nth i (FiniteData.data_arguments q) Bottom).
Definition indices q := seq 0 q.

Inductive polynomial :=
| arg (i:nat) | origin | next (x:polynomial)
| plus (x y:polynomial) | times (x y:polynomial).
Fixpoint interpret q x (vs:list expr) :=
 match x with
 | arg i => nth i vs bottom | origin => data q 1
 | next a => call (data q 2) (interpret q a vs)
 | plus a b => spine [interpret q a vs;interpret q b vs] (data q 3)
 | times a b => spine [interpret q a vs;interpret q b vs] (data q 4)
 end.
Fixpoint value c x (vs:list nat) :=
 match x with
 | arg i => nth i vs 0 | origin => 0
 | next a => Nat.min c (S(value c a vs))
 | plus a b => Nat.min c (value c a vs+value c b vs)
 | times a b => Nat.min c (value c a vs*value c b vs)
 end.
Inductive atom := equal (x y:polynomial) | leq (x y:polynomial).
Definition ends a := match a with equal x y|leq x y=>(x,y) end.
Definition formula q a vs :=
 let '(x,y):=ends a in negate(spine [interpret q x vs;interpret q y vs]
   (data q (match a with equal _ _=>6|leq _ _=>7 end))).
Definition truth c a vs := let '(x,y):=ends a in
 (match a with equal _ _=>Nat.eqb|leq _ _=>Nat.leb end)(value c x vs)(value c y vs).

Record horn := rule {arity:nat; hypotheses:list atom; conclusion:atom}.
Definition laws :=
 let x:=arg 0 in let y:=arg 1 in let z:=arg 2 in let w:=arg 3 in
 [rule 1 [] (equal x x);
  rule 2 [equal x y] (equal y x);
  rule 3 [equal x y;equal y z] (equal x z);
  rule 2 [equal x y] (equal (next x) (next y));
  rule 4 [equal x y;equal z w] (equal (plus x z) (plus y w));
  rule 4 [equal x y;equal z w] (equal (times x z) (times y w));
  rule 4 [equal x y;equal z w;leq x z] (leq y w);
  rule 1 [] (leq x x);
  rule 3 [leq x y;leq y z] (leq x z);
  rule 1 [] (equal (plus origin x) x);
  rule 2 [] (equal (plus (next x) y) (next (plus x y)));
  rule 1 [] (equal (times origin x) origin);
  rule 2 [] (equal (times (next x) y) (plus y (times x y)));
  rule 1 [] (equal (times x origin) origin);
  rule 1 [] (leq x (next x));
  rule 2 [] (leq x (plus x y));
  rule 2 [] (leq y (plus x y));
  rule 2 [leq (next origin) y] (leq x (times x y));
  rule 2 [leq (next origin) x] (leq y (times x y))].
Definition arrows := fold_right arrow.
Definition body q H vs := arrows (formula q (conclusion H) vs)
 (map (fun a=>formula q a vs)(hypotheses H)).

(** Binders 0..3 name the selectors, 4..7 their guards. 8 is the
    argument of a motive, 9 the rank-two padding, 10..12 the Horn
    assumptions, 13 the final challenge, 14 the admission motive. *)
Definition guard_lams q n t := fold_right (fun i b=>
 lambda i (carrier q) (lambda (4+i)(call(data q 5)(name i)) b)) t (indices n).
Definition choose_point q (i:nat) := lambda 14 (arrow (carrier q)(closed (𝓤 3)))
 (fold_right (fun j b=>lambda (16+j)(call(name 14)(at_point q j)) b)
   (name (16+i)) (indices q)).
Definition point_leaf c H vs :=
 let bs:=map (fun a=>truth c a vs) (hypotheses H) in
 let answer:=truth c (conclusion H) vs in
 let failure:=find (fun i=>negb(nth i bs true))(indices(length bs)) in
 fold_right (fun i b=>lambda (10+i)(negate(closed (@entry 0 (nth i bs true)))) b)
   (lambda 13 (closed (@entry 0 answer))
     (if answer then name 13 else call (name (10+option_rect (fun _=>nat) (fun i=>i) 0 failure)) (closed top_proof)))
   (indices(length bs)).
Definition unit2 := lambda 9 (closed Top) (name 9).
Definition padded A := arrow (closed FiniteLawElimination.J2) A.

(** The recursive parameter counts the at most four symbolically bound
    selectors. A guard chooses among q actual recursive branch terms. *)
Fixpoint split q (todo:list nat) (prefix:list nat)
 (goal:list expr->expr) (leaf:list nat->expr) : expr :=
 match todo with
 | [] => leaf prefix
 | i::rest =>
   let args:=map (at_point q) prefix ++ [name 8] ++ map name rest in
   let motive:=lambda 8 (carrier q) (padded(goal args)) in
   let cases:=map (fun j=>lambda 9 (closed FiniteLawElimination.J2)
                (split q rest (prefix++[j]) goal leaf)) (indices q) in
   call (spine cases (call (name(4+i)) motive)) unit2
 end.
Definition horn_term q H := guard_lams q (arity H)
 (split q (indices(arity H)) [] (body q H) (point_leaf (pred q) H)).

(** Admission is rank four. Open the output guard first and enumerate
    into P(op args), at its literal rank three. *)
Definition admission q n op := guard_lams q n
 (lambda 14 (arrow (carrier q)(closed (𝓤 3)))
 (fold_right (fun i b=>lambda (16+i)(call(name 14)(at_point q i)) b)
 (split q (indices n) [] (fun vs=>call(name 14)(interpret q op vs))
   (fun vs=>name(16+value (pred q) op vs))) (indices q))).
Definition observation q := map closed (FiniteData.data_arguments q) ++
 [choose_point q 0; admission q 1 (next(arg 0));
  admission q 2 (plus(arg 0)(arg 1)); admission q 2 (times(arg 0)(arg 1))] ++
 map (horn_term q) laws.
Definition challenge q A := finish(lambda 15 A
 (call (spine (observation q) (name 15)) (closed top_proof))).
Definition neq m n := challenge (2+Nat.min m n)
 (closed (EqAt(numeral m)(numeral n))).
Definition no_back n := challenge (2+n) (closed (LeAt(numeral(S n))(numeral n))).
