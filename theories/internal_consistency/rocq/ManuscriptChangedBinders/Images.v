(** Open the four actual shift rows in one raw model. No output syntax
    or shifted scope is needed at the call site. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedBeta Require Numeral.
From ManuscriptMeasuredBinder Require Select.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticPolynomialShift ArithmeticPolynomialShiftSyntax
 ArithmeticEquality ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticAdditionCancellation
 ArithmeticSourceModelWitnesses ArithmeticSuccessorDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation px:=Workspace.price.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation res:=ArithmeticPolynomialShiftSyntax.result.
Definition image W R n k x y:=And(row W R Shift[k;x;y])(row W R Scope[Succ n;y]).
Lemma image_ren W R n k x y f:rename_formula f(image W R n k x y)=
 image(rn f W)(rn f R)(rn f n)(rn f k)(rn f x)(rn f y).
Proof. unfold image;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma choose G W R n k x Z (r:derives G(res W R n k x))
 (use:forall J f,mv G J f->forall y,derives J(image(rn f W)(rn f R)(rn f n)(rn f k)(rn f x)y)->derives J(rename_formula f Z)):
 derives G Z.
Proof. eapply ex_elim;[exact r|].
 match goal with |-derives (?b::?gg) _=>exact(use _ S(ArithmeticSourceModelWitnesses.under_binder G b)(Var 0)(and_right _ _ _(here gg b)))end.
Qed.
Lemma select G W R n k x z (raw:derives G(model W R(Succ W)))(room:le G(px z)W)
 (dn:le G n z)(xx:le G x z)(kk:le G k n)(sc:derives G(row W R Scope[n;x])):derives G(res W R n k x).
Proof.
 pose(a:=fun i=>match i with O=>n|_=>x end).
 assert(fit:Workspace.small G a z)by(intros [|i];assumption).
 apply(ArithmeticPolynomialShift.construct _ _ _ _ _ _ _ _ raw raw);[|exact kk|exact sc].
 exact(transitive _ _ _ _ (Workspace.pay G(ArithmeticPolynomialShiftSyntax.capacity(Var 0)(Var 1))a z ltac:(vm_compute;lia)fit)room).
Qed.

Definition pair W R n k A B:=And(res W R n k A)(res W R n k B).
Lemma pair_ren W R n k A B f:rename_formula f(pair W R n k A B)=
 pair(rn f W)(rn f R)(rn f n)(rn f k)(rn f A)(rn f B).
Proof. unfold pair;cbn [rename_formula];rewrite !ArithmeticPolynomialShiftSyntax.result_rename;reflexivity. Qed.
Definition done2 W R n k A B a b:=And(image W R n k A a)(image W R n k B b).
Lemma done_ren W R n k A B a b f:rename_formula f(done2 W R n k A B a b)=
 done2(rn f W)(rn f R)(rn f n)(rn f k)(rn f A)(rn f B)(rn f a)(rn f b).
Proof. unfold done2;cbn [rename_formula];rewrite !image_ren;reflexivity. Qed.
Theorem both G W R n k A B Z (rows:derives G(pair W R n k A B))
 (use:forall J f,mv G J f->forall a b,derives J(done2(rn f W)(rn f R)(rn f n)(rn f k)(rn f A)(rn f B)a b)->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(choose _ _ _ _ _ _ _ (and_left _ _ _ rows));intros J f m a left.
 pose proof(m _ (and_right _ _ _ rows))as r;rewrite ArithmeticPolynomialShiftSyntax.result_rename in r.
 eapply(choose _ _ _ _ _ _ _ r);intros I g l b right;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(l _ left)as p;rewrite image_ren,!ArithmeticEquality.rename_term_comp in p.
 rewrite !ArithmeticEquality.rename_term_comp in right.
 exact(use _ _ (Select.join _ _ _ _ _ m l)(rn g a)b(and_intro _ _ _ p right)).
Qed.
Definition acts W R n A C x t A1 C1 x1 t1 dd:=
 And(done2 W R n Zero A C A1 C1)
 (And(done2 W R(Succ n)(Succ Zero)x t x1 t1)(row W R Natural[dd;Succ(Succ n)])).
Lemma acts_ren W R n A C x t A1 C1 x1 t1 dd f:rename_formula f(acts W R n A C x t A1 C1 x1 t1 dd)=
 acts(rn f W)(rn f R)(rn f n)(rn f A)(rn f C)(rn f x)(rn f t)(rn f A1)(rn f C1)(rn f x1)(rn f t1)(rn f dd).
Proof. unfold acts;cbn [rename_formula];rewrite !done_ren,fact_rename;reflexivity. Qed.
Theorem open_all G W R n A C x t z Z (raw:derives G(model W R(Succ W)))
 (room:le G(px z)W)(dn:le G(Succ n)z)
 (one:derives G(pair W R n Zero A C))(two:derives G(pair W R(Succ n)(Succ Zero)x t))
 (use:forall J f,mv G J f->forall A1 C1 x1 t1 dd,
  derives J(acts(rn f W)(rn f R)(rn f n)(rn f A)(rn f C)(rn f x)(rn f t)A1 C1 x1 t1 dd)->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(Numeral.successor G z W W R(Succ n) Z
 (transitive _ _ _ _ dn(ArithmeticAdditionCancellation.extend_right _ _ _))
 (transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 128 256 ltac:(lia) G z)room)(reflexive _ _)raw).
 intros I f l dd _ num.
 pose proof(l _ one)as p;rewrite pair_ren in p.
 eapply(both _ _ _ _ _ _ _ _ p);intros J g m A1 C1 first.
 pose(m1:=Select.join _ _ _ _ _ l m).
 pose proof(m1 _ two)as q;rewrite pair_ren in q.
 eapply(both _ _ _ _ _ _ _ _ q);intros K b v x1 t1 second.
 rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(v _ first)as ff;rewrite done_ren in ff.
 pose proof(v _ (m _ num))as nn;rewrite !fact_rename in nn;cbn[map rename_term]in nn.
 unfold m1 in *;cbn [rename_term]in ff,second,nn;repeat rewrite ArithmeticEquality.rename_term_comp in ff;repeat rewrite ArithmeticEquality.rename_term_comp in second;repeat rewrite ArithmeticEquality.rename_term_comp in nn.
 apply(use K _ (Select.join _ _ _ _ _ (Select.join _ _ _ _ _ l m)v)
   (rn b A1)(rn b C1)x1 t1(rn b(rn g dd))).
 unfold acts;rewrite ArithmeticEquality.rename_term_comp.
 exact(and_intro _ _ _ ff(and_intro _ _ _ second nn)).
Qed.
Print Assumptions open_all.
