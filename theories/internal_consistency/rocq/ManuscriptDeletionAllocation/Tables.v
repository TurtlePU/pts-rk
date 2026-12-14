(** Allocate all ten new table numbers. The six-rule receiver uses the
    final raw table as its oracle. Each numeric witness retains its bound. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticDomainSyntax
 ArithmeticSourceModelWitnesses ArithmeticFiniteSetActions ArithmeticTermTowerBounds
 ArithmeticIteratedEnvironmentBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Room Supply.
From ManuscriptPassCertificateCost Require Rewrite.
From ManuscriptFixedPass Require Allocation.
From ManuscriptArithmeticPass Require RawViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Definition level i:=nth i [256;512;768;1024;1536;1792;320;832] 0.
Definition kind i:=match i with 4=>Supply.typing|5=>Supply.labels|_=>Supply.raw end.
Definition chosen G v R a:=Supply.chosen 8 G kind (fun i=>it(level i)v)(Room.raw v)R a.
Definition bill v:=Supply.price(Room.marks v).
Lemma bound G v h x (paid:derives G(Le x(Supply.price(it h v)))) (height:h<=1792):
 derives G(Le x(bill v)).
Proof. eapply transitive;[exact paid|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone,
 ArithmeticTermTowerBounds.height_monotone,height]. Qed.
Lemma receivers G v Z
 (go:forall J f,mv G J f->forall R a,
 derives J(Le R(bill(rn f v)))->derives J(RawViews.old(Room.raw(rn f v))R)->
 chosen J(rn f v)R a->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Supply.open_one Supply.raw G(Room.raw v)Zero Zero);intros J f m R fee raw.
 unfold Room.raw in raw,fee;rewrite ArithmeticTermTowerBounds.iterate_rename in raw,fee.
 eapply(Supply.collect 8 J kind(fun i=>it(level i)(rn f v))(Room.raw(rn f v))R).
 intros K g l a rows. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(go K _ (Supply.join _ _ _ _ _ m l)(rn g R)a).
 - pose proof(l _ fee)as paid.
   change(derives K(Le(rn g R)(Supply.price(rn g(it 1280(rn f v))))))in paid.
   rewrite ArithmeticTermTowerBounds.iterate_rename,rename_term_comp in paid.
   exact(bound _ _ _ _ paid ltac:(lia)).
 - change(derives J(RawViews.old(Room.raw(rn f v))R))in raw.
   pose proof(l _ raw)as old. rewrite Allocation.old_ren in old.
   unfold Room.raw in *;rewrite ArithmeticTermTowerBounds.iterate_rename,rename_term_comp in old;exact old.
 - intros i small. destruct(rows i small)as [b t];split.
   + change(derives K(Le(a i)(Supply.price(it(level i)(rn (fun j=>g(f j))v))))).
     rewrite <-(rename_term_comp v g f),<-(ArithmeticTermTowerBounds.iterate_rename (level i)(rn f v)g);exact b.
   + change(derives K(Supply.real(kind i)(it(level i)(rn (fun j=>g(f j))v))
      (it 1280(rn (fun j=>g(f j))v))(rn g R)(a i))).
     rewrite <-(rename_term_comp v g f),<-(ArithmeticTermTowerBounds.iterate_rename (level i)(rn f v)g),
       <-(ArithmeticTermTowerBounds.iterate_rename 1280(rn f v)g);exact t.
Qed.
Theorem allocate G v Z
 (go:forall J f,mv G J f->forall R a T,
 derives J(Le R(bill(rn f v)))->derives J(RawViews.old(Room.raw(rn f v))R)->
 chosen J(rn f v)R a->derives J(Le T(bill(rn f v)))->
 derives J(Rewrite.table(Room.six(rn f v))T)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[exact(Rewrite.build G(Room.six v))|].
 match goal with |-derives (?A::?K) _=>
 pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);
 pose(b:=and_left _ _ _(here K A));pose(tr:=and_right _ _ _(here K A))end.
 unfold shift_formula;eapply(receivers _(rn S v));intros K g l R a fee raw rows.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite rename_term_comp in fee,raw,rows.
 apply(go K _ (Supply.join _ _ _ _ _ m l) R a (rn g(Var 0)) fee raw rows).
 - pose proof(l _ b)as B.
   change(derives K(Le(rn g(Var 0))(Supply.price(rn g(rn S(Room.six v))))))in B.
   unfold Room.six in B;rewrite !ArithmeticTermTowerBounds.iterate_rename,rename_term_comp in B.
   exact(bound _ _ _ _ B ltac:(lia)).
 - pose proof(l _ tr)as t;rewrite Rewrite.table_ren in t;unfold shift_term, Room.six in t.
   rewrite !ArithmeticTermTowerBounds.iterate_rename,rename_term_comp in t;exact t.
Qed.
Print Assumptions allocate.
