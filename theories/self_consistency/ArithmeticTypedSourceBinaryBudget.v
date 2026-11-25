(** A bound on the decoded original tree from its actual binary serialization, independent of the checker carrier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticBinarySerializationRecovery ArithmeticCertificateMassEnvelope ArithmeticNumeralDeductions ArithmeticAdditionOrder ArithmeticMultiplicationLaws ArithmeticExponentLaws.
Module ArithmeticTypedSourceBinaryBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.

Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.

Import StructuralCodes ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticTreeCodes.ArithmeticTreeCodes.
Definition scale d:=Mul (numeral 8) d.
Definition budget d c:=ArithmeticCertificateMassEnvelope.holds (scale d) c.
Lemma budget_rename c d f : rename_formula f (budget d c)=budget (rename_term f d) (rename_term f c).
Proof. unfold budget;rewrite ArithmeticCertificateMassEnvelope.holds_rename;reflexivity. Qed.
Lemma budget_subst c d f : subst_formula f (budget d c)=budget (subst_term f d) (subst_term f c).
Proof. unfold budget;rewrite ArithmeticCertificateMassEnvelope.holds_subst;reflexivity. Qed.
Definition transport G c d x z (C:derives G (Eq c x)) (D:derives G (Eq d z)) (H:derives G (budget d c)) : derives G (budget z x).
Proof. eapply ArithmeticCertificateMassEnvelope.equal;[apply multiplication_right;exact D|exact C|exact H]. Defined.
Definition scale_pair G d e : derives G (Le (Succ (Add (scale d) (scale e))) (scale (Succ (Add d e)))).
Proof.
 unfold scale;eapply right_equality;[apply symmetry;apply arithmetic,multiplication_successor|].
 eapply left_equality;[apply successor,ArithmeticMultiplicationLaws.distribute_right|].
 eapply left_equality;[apply ArithmeticExponentLaws.addition_one|].
 apply ArithmeticAdditionOrder.right_monotone;apply (ArithmeticNumeralDeductions.order 8 1 ltac:(lia)).
Defined.
Definition combine G a b d e (HX:derives G (budget d a)) (HY:derives G (budget e b)) :
 derives G (budget (Succ (Add d e)) (pair_term a b)).
Proof. eapply ArithmeticCertificateMassEnvelope.monotone;[apply scale_pair|apply ArithmeticCertificateMassEnvelope.pair;assumption]. Defined.
Definition at_word V R c:=ArithmeticBoundedQuantifierBlocks.alls 2 V
 (Imp (fact (up 2 R) (Succ (up 2 V)) Binary [up 2 c;Var 1;Var 0]) (budget (Var 0) (up 2 c))).
Definition property V R:=at_word (shift_term V) (shift_term R) (Var 0).
Lemma at_rename V R c f : rename_formula f (at_word V R c)=at_word (rename_term f V) (rename_term f R) (rename_term f c).
Proof. unfold at_word;rewrite all_block_rename;cbn [rename_formula];rewrite fact_rename,budget_rename;cbn [map rename_term];rewrite !up_rename;reflexivity. Qed.
Lemma at_subst V R c f : subst_formula f (at_word V R c)=at_word (subst_term f V) (subst_term f R) (subst_term f c).
Proof. unfold at_word;rewrite ArithmeticUniversalBlocks.block_subst;cbn [subst_formula];rewrite fact_subst,budget_subst;cbn [map subst_term];rewrite !lifted_up;reflexivity. Qed.
Lemma prop_inst V R c : inst c (property V R)=at_word V R c.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma prop_rename V R f : rename_formula (lift_rename f) (property V R)=property (rename_term f V) (rename_term f R).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_prop V R : past (property V R)=before (property (shift_term V) (shift_term R)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite prop_rename;reflexivity. Qed.
Lemma prop_bounded V R : bounded (property V R).
Proof. apply alls_bounded,bounded_imp;[apply fact_bounded|apply ArithmeticCertificateMassEnvelope.holds_bounded]. Qed.
Definition at_value G V R c b d (H:derives G (at_word V R c)) (B:derives G (fact R (Succ V) Binary [c;b;d])) : derives G (budget d c).
Proof.
 pose (s:=fun i=>match i with 0=>d|_=>b end).
 assert (BS:forall i,i<2->derives G (Le (s i) V)).
 { intros [|[|i]] Hi;try lia;apply reflects;[exact (field_bound G R (Succ V) Binary [c;b;d] 2 B)|exact (field_bound G R (Succ V) Binary [c;b;d] 1 B)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 2 G V _ s BS H) as Q;cbn [subst_formula] in Q;rewrite fact_subst,budget_subst in Q;
 cbn [map subst_term] in Q;rewrite !assign_up in Q;exact (imp_elim _ _ _ Q B).
Defined.
Definition prior G V R c a b d (P:derives G (before (property V R) c)) (H:derives G (fact R (Succ V) Binary [a;b;d]))
 (B:derives G (Le (Succ a) c)) : derives G (budget d a).
Proof. pose proof (use_row _ _ _ _ P B) as E;rewrite prop_inst in E;eapply at_value;[exact E|exact H]. Defined.
Definition atom_case G tag V R c b d : branch (binary_atom tag) G V R (Succ V) (invoke Binary [c;b;d]) (budget d c).
Proof.
 unfold branch;rewrite ArithmeticBinarySerializationRecovery.atom_size,raise_zero;cbn [context].
 pose (args:=[atom tag;Add (numeral 64) (Mul (numeral 2) (atom tag));numeral 6]).
 match goal with |-derives ?C _=>
 pose proof (argument C (binary_atom tag) R (Succ V) Binary args [c;b;d] 0 eq_refl (here _ _)) as EC;
 pose proof (argument C (binary_atom tag) R (Succ V) Binary args [c;b;d] 2 eq_refl (here _ _)) as ED end.
 rewrite ArithmeticBinarySerializationRecovery.atom_size in EC,ED;cbn [args nth] in EC,ED;unfold up in EC,ED;
 rewrite term_identity in EC,ED.
 eapply transport;[exact EC|exact ED|].
 eapply ArithmeticCertificateMassEnvelope.monotone;[|apply ArithmeticCertificateMassEnvelope.opaque].
   eapply right_equality;[apply symmetry,ArithmeticNumeralDeductions.multiply|].
   apply (ArithmeticNumeralDeductions.order (8*6) (S (tag_number tag)));destruct tag;cbn;lia.
Defined.
Definition atom_cases G tags V R c b d : branches (map binary_atom tags) G V R (Succ V) (invoke Binary [c;b;d]) (budget d c).
Proof. induction tags;[exact tt|split;[apply atom_case|exact IHtags]]. Defined.
Definition pair_case G V R c b d (P:derives G (before (property V R) c)) :
 branch binary_pair G V R (Succ V) (invoke Binary [c;b;d]) (budget d c).
Proof.
 pose proof (push 7 V G _ P) as PP;unfold raise in PP;rewrite before_rename,prop_rename in PP.
 unfold branch;change (local_count binary_pair) with 7;unfold raise;rewrite budget_rename.
 pose (args:=[pair_term (Var 0) (Var 1);Var 2;Succ (Add (Var 4) (Var 6))]).
 match goal with |-derives ?C _=>
 pose proof (argument C binary_pair R (Succ V) Binary args [c;b;d] 0 eq_refl (here _ _)) as EC;
 pose proof (argument C binary_pair R (Succ V) Binary args [c;b;d] 2 eq_refl (here _ _)) as ED;
 pose proof (premise C binary_pair R (Succ V) (invoke Binary [c;b;d]) 0 Binary [Var 0;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HA;
 pose proof (premise C binary_pair R (Succ V) (invoke Binary [c;b;d]) 1 Binary [Var 1;Var 5;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as HB end.
 cbn [args nth] in EC,ED;eapply transport;[exact EC|exact ED|].
 eapply combine;[eapply prior;[apply under;exact PP|exact HA|eapply right_equality;[exact EC|apply ArithmeticPairDeductions.left_bound]]|
 eapply prior;[apply under;exact PP|exact HB|eapply right_equality;[exact EC|apply ArithmeticPairDeductions.right_bound]]].
Defined.
Theorem all_bounds G V R (MR:derives G (model V R (Succ V))) : derives G (All (property V R)).
Proof.
 apply course_of_values;[apply prop_bounded|].
 pose proof (renaming _ _ S MR) as PM;rewrite model_rename in PM.
 apply all_intro,imp_intro.
 match goal with |-derives ?C _=>assert (P:derives C (before (property (shift_term V) (shift_term R)) (Var 0))) by
 (refine (eq_rect _ (fun A=>derives C A) _ _ (past_prop V R));apply here);
 pose proof (push 2 (shift_term V) C _ P) as PP;pose proof (push 2 (shift_term V) C _ (under _ _ _ PM)) as PQ end.
 unfold raise in PP,PQ;rewrite before_rename,prop_rename in PP;rewrite model_rename in PQ.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply (ArithmeticHornCases.checker _ Binary _ _ _ [up 2 (Var 0);Var 1;Var 0]);[split;[apply pair_case;apply under;exact PP|apply atom_cases]|apply under;exact PQ|eapply and_left;apply here|eapply and_right;apply here].
Qed.
Theorem bound G V R c b d (MR:derives G (model V R (Succ V))) (H:derives G (fact R (Succ V) Binary [c;b;d])) : derives G (budget d c).
Proof. pose proof (all_elim _ _ c (all_bounds G V R MR)) as P;rewrite prop_inst in P;eapply at_value;[exact P|exact H]. Qed.
Definition sentence:=ArithmeticQuantifierBlocks.alls 5
 (Imp (model (Var 4) (Var 3) (Succ (Var 4))) (Imp (fact (Var 3) (Succ (Var 4)) Binary [Var 2;Var 1;Var 0]) (budget (Var 0) (Var 2)))).
Theorem universal : derives [] sentence.
Proof. do 5 apply all_intro;do 2 apply imp_intro;eapply bound;[apply under,here|apply here]. Qed.
End ArithmeticTypedSourceBinaryBudget.
Print Assumptions ArithmeticTypedSourceBinaryBudget.all_bounds.
Print Assumptions ArithmeticTypedSourceBinaryBudget.bound.
Print Assumptions ArithmeticTypedSourceBinaryBudget.universal.
