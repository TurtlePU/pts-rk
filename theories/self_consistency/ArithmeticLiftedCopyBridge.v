(** Reuse the exact copy selected by a contraction in the single external
    copy observer of the lifted pass, preserving its result stamp. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticFormulaActions ArithmeticCallCongruence ArithmeticContractumStampStore ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStampCopyProgram ArithmeticStampCopySupply ArithmeticStampCopyStorage ArithmeticRankedSubstitutionBudget ArithmeticRankedCompactRows ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepStep ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformSweepProvenance ArithmeticUniformContractumSupply ArithmeticGuardedContractumAmbient ArithmeticLiftedPassStorage ArithmeticLiftedPassConstructors ArithmeticLiftedPassProgram ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticLiftedCopyBridge.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation box:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready.
Local Abbreviation bound:=ArithmeticLiftedPassStorage.bound.
Local Abbreviation cost:=ArithmeticLiftedPassStorage.cost.
Local Abbreviation cm:=ArithmeticStampCopyProgram.model.
Local Abbreviation cp:=ArithmeticStampCopyProgram.copied.
Local Abbreviation cap:=ArithmeticStampCopySupply.copy_cap.
Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified.
Local Abbreviation edges:=ArithmeticUniformSweepProvenance.call_edges.
Definition raw_equations G p q old s r (M:derives G (ready p q)) (D:derives G (edges q old s r)):derives G (And (Eq (r 0) (p 11)) (Eq (r 1) (p 12))).
Proof. apply and_intro;eapply transitivity;first [exact (and_left _ _ _ D)|exact (and_left _ _ _ (and_right _ _ _ D))|exact (and_left _ _ _ M)|exact (and_left _ _ _ (and_right _ _ _ M))]. Defined.
Definition switch G V R T U W Z (E:derives G (Eq R T)) (F:derives G (Eq U W)) (M:derives G (cm V R (Succ U) Z)):derives G (cm V T (Succ W) Z).
Proof.
 pose proof (eq_subst G R T (cm (shift_term V) (Var 0) (Succ(shift_term U)) (shift_term Z))) as a;unfold inst in a;rewrite !ArithmeticStampCopyProgram.model_subst in a;cbn [subst_term] in a;rewrite !instantiate_shift_term in a.
 pose proof (eq_subst G U W (cm (shift_term V) (shift_term T) (Succ(Var 0)) (shift_term Z))) as b;unfold inst in b;rewrite !ArithmeticStampCopyProgram.model_subst in b;cbn [subst_term] in b;rewrite !instantiate_shift_term in b;exact (b F (a E M)).
Defined.
Definition cost_end G B W d l U V (E:derives G (Eq U V)):derives G (Eq (cost B W d l U) (cost B W d l V)).
Proof.
 assert (W0:derives G (Eq (Add B (Add (ArithmeticContractumStampStore.price B W d l) (Add l U))) (Add B (Add (ArithmeticContractumStampStore.price B W d l) (Add l V))))) by (repeat apply addition_right;exact E).
 unfold cost,ArithmeticStampCopyProgram.query,invoke;cbn [tuple_term];repeat first [exact W0|apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal].
Defined.
Definition fixed G p q old s d r P C l h (M:derives G (ready p q)) (D:derives G (edges q old s r)) (F:frame G p old s d r P) (Z:derives G (cert (worker p s r d) C l h)):
 derives G (cp (p 13) (bound p (p 11)) (r 7) Zero (r 3) (r 11) l).
Proof.
 pose proof (raw_equations G p q old s r M D) as eqs.
 pose proof (ArithmeticUniformSweepBetaSource.right _ _ _ _ _ _ _ F) as A.
 pose proof (ArithmeticRankedCompactRows.field G (ArithmeticUniformRankedNodes.pars p) d (s 1) (r 6) (r 7) (s 7) (r 8) 3 (and_left _ _ _ (and_left _ _ _ A))) as L.
 pose (V:=cap (worker p s r d));assert (room:derives G (Le V (bound p (p 11)))).
 { change (derives G (Le (cost (rank p) (p 1) d (r 7) (r 0)) (bound p (p 11))));eapply left_equality;[apply symmetry;exact (cost_end _ (rank p) (p 1) d (r 7) (r 0) (p 11) (and_left _ _ _ eqs))|apply ArithmeticLiftedPassStorage.monotone;[exact (ArithmeticUniformSweepBetaSource.paid _ _ _ _ _ _ _ F)|exact L]]. }
 eapply (ArithmeticLiftedPassStorage.copy_to G V (bound p (p 11)) (p 12) (p 11) C (p 13));[exact room|eapply switch;[eapply and_right;exact eqs|eapply and_left;exact eqs|eapply and_left;exact Z]|eapply and_left;do 2 eapply and_right;exact M|eapply and_left;eapply and_right;exact Z].
Qed.
End ArithmeticLiftedCopyBridge.
Print Assumptions ArithmeticLiftedCopyBridge.fixed.
