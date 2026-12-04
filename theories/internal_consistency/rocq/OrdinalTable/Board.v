(** The local row operations at an arbitrary selected valuation. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From ModelData Require Lookup.
From OrdinalTable Require Check.
Import ListNotations FirstOrder FunctionalSyntax.
Definition raised {n} (e:nat->term n) i := trename fsucc (e i).
Local Abbreviation lift := (trename fsucc).
Local Abbreviation v0 := (variable fzero).
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Local Abbreviation rhs h := (conjunction_right _ _ _ _ h).
Local Abbreviation mp d h := (implication_elim _ _ _ _ d h).
Definition table {n} (e:nat->term n) := fm e Check.validator.
Definition ord {n} (e:nat->term n) i x := Lookup.row (e 2) (e 9) i x.
Definition mem {n} (e:nat->term n) z x := Lookup.row (e 2) (e 3) z x.
Definition cell {n} (e:nat->term n) i x := conjunction (less_equal x (e 1)) (ord e i x).
Lemma table_ren {n} (e:nat->term n) : frename fsucc (table e)=table (raised e).
Proof. apply Cut.template_ren;reflexivity. Qed.
Lemma cell_ren {n} (e:nat->term n) i x : frename fsucc (cell e i x)=cell (raised e) (lift i) (lift x).
Proof. unfold cell,ord;cbn [frename];rewrite Lookup.row_ren;reflexivity. Qed.

Local Definition inside p := match p with All _ b=>b | _=>Bot end.
Local Definition rest p := match p with Arr _ b=>b | _=>Bot end.
Local Definition down p := rest(inside p).
Lemma select {n} G (e:nat->term n) i (world:derives G(table e))(fit:derives G(less_equal i (e 0))) :
 derives G (existential (cell (raised e) (lift i) v0)).
Proof.
 pose proof (mp (all_read G e 20 (inside Check.total) i (lhs(rhs world))) fit) as has. exact has.
Qed.
Lemma single {n} G (e:nat->term n) i x y (world:derives G(table e))
 (fit:derives G(less_equal i (e 0)))(cx:derives G(cell e i x))(cy:derives G(cell e i y)) :
 derives G(equal x y).
Proof.
 pose (one:=mp (all_read G e 20 (inside Check.function) i (lhs(rhs(rhs world)))) fit).
 pose (two:=mp (all_read G (set e 20 i) 21 (inside(down Check.function)) x one) (lhs cx)).
 pose (three:=mp (all_read G (set (set e 20 i) 21 x) 22 (inside(down(down Check.function))) y two) (lhs cy)).
 exact (mp three (conjunction_intro _ _ _ _ (rhs cx) (rhs cy))).
Qed.
Lemma empty {n} G (e:nat->term n) x z (world:derives G(table e))
 (fit:derives G(less_equal zero (e 0)))(cx:derives G(cell e zero x))
 (fz:derives G(less_equal z (e 1))) : derives G(neg(mem e z x)).
Proof.
 pose (base:=lhs world).
 pose (c0:=conjunction_intro _ _ _ _ (lhs base) (lhs(rhs base))).
 pose (eqx:=single G e zero zero x world fit c0 cx).
 pose (clear0:=mp (all_read G e 23 (inside Check.empty_column) z (rhs(rhs base))) fz).
 exact (Lookup.move G false (e 2)(e 3) z zero z x (equality_refl _ _ _) eqx clear0).
Qed.
Lemma next {n} G (e:nat->term n) i x y z (world:derives G(table e))
 (fit:derives G(less_equal i (e 0)))(more:derives G(less_equal (successor i) (e 0)))
 (cx:derives G(cell e i x))(cy:derives G(cell e (successor i) y))(fz:derives G(less_equal z (e 1))) :
 derives G(iff (mem e z y) (disjunction (equal z x) (mem e z x))).
Proof.
 pose (one:=mp (mp (all_read G e 20 (inside Check.step) i (rhs(rhs(rhs world)))) fit) more).
 pose (two:=mp (all_read G (set e 20 i) 21 (inside(rest(down Check.step))) x one) (lhs cx)).
 pose (three:=mp (all_read G (set (set e 20 i) 21 x) 22 (inside(down(rest(down Check.step)))) y two) (lhs cy)).
 pose (col:=mp three (conjunction_intro _ _ _ _ (rhs cx) (rhs cy))).
 exact (mp (all_read G (set (set (set e 20 i) 21 x) 22 y) 23 (inside Check.insert_column) z col) fz).
Qed.
Print Assumptions next.
