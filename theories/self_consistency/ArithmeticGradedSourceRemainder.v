(** The stamp belongs to the very digit selected by the stored pass history.
    At cap zero the terminal digit acquires a genuine normality observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticFiniteSetActions ArithmeticBoundedBlockMapping ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticFusedZeroFrameWitnesses
 ArithmeticSourceModelWitnesses ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticLambdaWorkerProfile
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticTypedSourceParallelContractum ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticSourceContractumGrades ArithmeticTypedContractumInitialization ArithmeticZeroStampObservation ArithmeticContractumStampStore ArithmeticHornModelSubstitution ArithmeticDigitSubstitution.
Module ArithmeticGradedSourceRemainder.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation point:=ArithmeticTypedSourceParallelContractum.next_value.
Local Abbreviation subst:=ArithmeticParallelPassViewSyntax.contracted.
Local Abbreviation stamp:=ArithmeticSourceContractumGrades.stamp.
Local Abbreviation certified:=ArithmeticTypedContractumInitialization.certified.
Definition graded P (q:fs) n t x L r u g:=BEx (q 0)
 (And (point (ren S q) (shift_term n) (shift_term t) (shift_term x) (shift_term L) (shift_term r) (shift_term u) (Var 0))
 (stamp (rename_parameters S P) (shift_term(q 2)) (shift_term r) (shift_term n) (Var 0) (shift_term g))).
Definition enrich G P q n t x L r u g (H:derives G (next q n t x L r u))
 (typed:forall J f y,ext G J f->derives J (subst (ren f q) (rn f t) (rn f x) y)->
 derives J (stamp (rename_parameters f P) (rn f (q 2)) (rn f r) (rn f n) y (rn f g))):derives G (graded P q n t x L r u g).
Proof. unfold graded,next;refine (ArithmeticBoundedBlockMapping.map_block 1 (q 0) G _ _ _ H);apply and_intro;[apply here|].
 eapply (typed _ S (Var 0));[intros B A;apply under,under,renaming;exact A|eapply and_left;eapply and_right;apply here].
Qed.
Definition at_zero G B W k n t g (Z:derives G (Eq k Zero)) (E:derives G (certified B W k n t g)):derives G (certified B W Zero n t g).
Proof. pose proof (eq_subst G k Zero (certified (shift_term B) (shift_term W) (Var 0) (shift_term n) (shift_term t) (shift_term g))) as f.
 assert (sub0:forall B0 W0 k0 n0 t0 g0 a,subst_formula a (certified B0 W0 k0 n0 t0 g0)=certified (subst_term a B0) (subst_term a W0) (subst_term a k0) (subst_term a n0) (subst_term a t0) (subst_term a g0)).
 { intros;unfold certified,BEx;cbn [subst_formula subst_term];rewrite ArithmeticHornModelSubstitution.original_model_subst,ArithmeticTypedContractumInitialization.stored_sub;cbn [subst_term];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. }
 unfold inst in f;rewrite !sub0 in f;cbn [subst_term replace_zero] in f;rewrite !instantiate_shift_term in f;exact (f Z E).
Defined.
Definition ends G M Q n y u r (Z:derives G (Eq r Zero)) (H:derives G (ArithmeticLambdaWorkerProfile.prefix M Q n y u r)):derives G (Eq y u).
Proof. eapply ex_elim;[exact H|];match goal with |-derives (?D::?J) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G D);pose proof (and_right _ _ _ (here J D)) as h end.
 eapply (ArithmeticNormalHistoryTraversal.finish _ (shift_term M) (Var 0) (shift_term r));[exact (m _ Z)|eapply ArithmeticNormalHistorySyntax.last;exact h|eapply ArithmeticNormalHistorySyntax.initial;exact h].
Qed.
Definition terminal G P q n t x L r u g A (Z:derives G (Eq r Zero)) (H:derives G (graded P q n t x L r u g))
 (use:forall J f N,ext G J f->derives J (conditions N)->derives J (normal N (rn f n) (rn f u))->derives J (rename_formula f A)):derives G A.
Proof.
 eapply ex_elim;[exact H|];match goal with |-derives (?C::?J) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G C);
 pose proof (and_right _ _ _ (here J C)) as both end.
 pose proof (and_left _ _ _ both) as path;pose proof (and_right _ _ _ both) as grade.
 pose proof (ends _ (shift_term (q 0)) (shift_term (q 5)) (shift_term n) (Var 0) (shift_term u) (shift_term r) (m _ Z) (and_right _ _ _ (and_right _ _ _ path))) as eq.
 pose proof (at_zero _ _ _ _ _ _ _ (m _ Z) grade) as zero.
 eapply ArithmeticZeroStampObservation.fresh;[exact zero|];intros J f N v md nf.
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp;eapply (use J (fun i=>f(S i)) N);[intros B D;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (v _ (m _ D))|exact md|].
 rewrite <-(rename_term_comp n f S),<-(rename_term_comp u f S).
 eapply ArithmeticFactTransport.transport;[|exact nf];split;[apply eq_reflexivity|split;[exact (v _ eq)|exact tt]].
Defined.
End ArithmeticGradedSourceRemainder.
Print Assumptions ArithmeticGradedSourceRemainder.enrich.
Print Assumptions ArithmeticGradedSourceRemainder.terminal.
