(** The bound, real signed row and structural trace share one witness. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticEquality ArithmeticCallArguments ArithmeticDomainSyntax ArithmeticTermTowerBounds.
From ManuscriptPassCertificateCost Require Rewrite Double.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptSignedSubstitution Require Export Frame.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition price e:=it 32(e 14).
Definition written e b n d x y:=fact(e 11)(Succ(e 10))(opcode_of b)[n;d;x;y].
Definition trace e d u:=Rewrite.row(e 12)(e 13)(e 14)(e 15)d u.
Definition answer e b n d x y:=BEx(price e)
 (And(written(RoundLogic.mapped shift_term e)b(shift_term n)(Var 0)(shift_term x)(shift_term y))
 (trace(RoundLogic.mapped shift_term e)(shift_term d)(Var 0))).
Lemma answer_ren e b n d x y f:rename_formula f(answer e b n d x y)=
 answer(RoundLogic.mapped(rn f)e)b(rn f n)(rn f d)(rn f x)(rn f y).
Proof. unfold answer,price,BEx,written,trace,Rewrite.row,RoundLogic.mapped;cbn[rename_formula];
 rewrite !fact_rename;cbn[map rename_term lift_rename];rewrite !ArithmeticFormulaActions.rename_shift,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma answer_sub e b n d x y s:subst_formula s(answer e b n d x y)=
 answer(RoundLogic.mapped(subst_term s)e)b(subst_term s n)(subst_term s d)(subst_term s x)(subst_term s y).
Proof. unfold answer,price,BEx,written,trace,Rewrite.row,RoundLogic.mapped;cbn[subst_formula];
 rewrite !fact_subst;cbn[map subst_term lift_subst];rewrite !ArithmeticDigitSubstitution.lift_shift,ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma put G e b n d x y u (cost:derives G(Le u(price e)))(row:derives G(written e b n u x y))
 (structural:derives G(trace e d u)):derives G(answer e b n d x y).
Proof. apply(ex_intro _ _ u);unfold inst,answer,written,trace,Rewrite.row,RoundLogic.mapped;cbn[subst_formula];
 rewrite !fact_subst;cbn[map subst_term replace_zero];rewrite !instantiate_shift_term.
 exact(and_intro _ _ _ cost(and_intro _ _ _ row structural)). Qed.
Lemma take G e b n d x y Z(H:derives G(answer e b n d x y))
 (go:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall u,derives J(Le u(price(RoundLogic.mapped(rn f)e)))->
 derives J(written(RoundLogic.mapped(rn f)e)b(rn f n)u(rn f x)(rn f y))->
 derives J(trace(RoundLogic.mapped(rn f)e)(rn f d)u)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact H|].
 match goal with |-derives (?A::?D) _=>pose(F:=here D A) end.
 apply(go _ S (ArithmeticSourceModelWitnesses.under_binder G _)(Var 0)).
 - unfold price,RoundLogic.mapped;rewrite <-ArithmeticTermTowerBounds.iterate_rename;exact(and_left _ _ _ F).
 - exact(and_left _ _ _(and_right _ _ _ F)).
 - exact(and_right _ _ _(and_right _ _ _ F)).
Qed.
Lemma endpoints G e b n d x y x' y'(L:derives G(Eq x x'))(R:derives G(Eq y y'))(H:derives G(answer e b n d x y)):derives G(answer e b n d x' y').
Proof. eapply take;[exact H|];intros J f m u c r s;rewrite answer_ren;eapply put;[exact c| |exact s].
 eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|exact(m _ L)|exact(m _ R)|exact r]. Qed.
Lemma small e b n d x y:bounded(answer e b n d x y).
Proof. apply bounded_ex,bounded_and;apply fact_bounded. Qed.
