(** The operator can end in any of the six rules, including a conversion.
    Extract the actual bare codomain erasure of its full product classifier. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticSourceModelWitnesses ArithmeticFormulaActions ArithmeticDigitSubstitution.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptDeletionSeed Require Import SeedRows SeedTyping.
From AgreementIntegration Require AgreementProductView.
From ManuscriptHitCaller Require ClassifierWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Definition found U H n D:=BEx U(erases(shift_term U)(shift_term H)(Succ(shift_term n))(shift_term D)(Var 0)).
Lemma found_ren U H n D f:rename_formula f(found U H n D)=found(rn f U)(rn f H)(rn f n)(rn f D).
Proof. unfold found,BEx;cbn [rename_formula];rewrite erases_ren;cbn [rn lift_rename];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma put G U H n D d (row:derives G(erases U H(Succ n)D d)):derives G(found U H n D).
Proof. apply(ex_intro _ _ d);unfold found,inst,erases;cbn [subst_formula];rewrite fact_subst;cbn [map subst_term replace_zero];
 rewrite !ArithmeticEquality.instantiate_shift_term;exact(and_intro _ _ _ (Workspace.field _ _ _ _ _ 2 row)row). Qed.
Lemma read G U H n D Z (h:derives G(found U H n D))
 (use:forall J f,moves G J f->forall d,derives J(erases(rn f U)(rn f H)(Succ(rn f n))(rn f D)d)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact h|];eapply(use _ S);[apply ArithmeticSourceModelWitnesses.under_binder|eapply and_right;apply here]. Qed.
Theorem from_operator (lookup:ClassifierWalk.variable) G V H W R U P K n C E c f a b A D g
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (dst:derives G(model U P(Succ U)))(recv:derives G(TypingProgram.model U P(Succ U)K))
 (room:derives G(Le(capacity(Add V W))U))(op:derives G(typed V H n C E c f(prod a b A D)g)):
 derives G(found U K n D).
Proof.
 pose(cl:=ClassifierWalk.at_receiver lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ raw six dst recv room op).
 eapply(SeedTyping.read _ _ _ _ _ cl);intros J h m y _ code;rewrite found_ren.
 pose proof(m _ recv)as joint;rewrite model_ren in joint.
 rewrite AgreementProductView.product_ren in code.
 eapply(AgreementProductView.open_product _ _ _ _ _ _ _ _ _ _ _ _ joint code).
 intros I k v mv view;rewrite found_ren;eapply put;exact(AgreementProductView.codomain_row _ _ _ _ _ _ _ _ _ _ _ _ view).
Qed.
Print Assumptions from_operator.
