(** An independent finite graph of the existing seven annotated original beta-step constructors. Its only external operation is the original Substitute relation. Source scope and source coverage are separate obligations; no typing or PTS rule is changed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHornProofs ArithmeticHornModelSubstitution ArithmeticFiniteComprehension ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornConstruction ArithmeticHornInstanceSyntax ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation ArithmeticLeastModelSubstitution ArithmeticBetaPrefix.
Module ArithmeticOriginalStepProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHornProofs.ArithmeticHornProofs ArithmeticLeastModelSubstitution.ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.

Definition query n t u:=invoke Context [n;t;u].
Definition beta_rule:=Rule {|head:=query (Var 0) (ArithmeticBetaPrefix.redex (Var 1) (Var 2) (Var 3)) (Var 4);
 premises:=[invoke Substitute [Zero;Var 3;Var 2;Var 4]];guards:=[]|} 0.
Definition left_rule q:=Rule {|head:=query (Var 0) (binary (tag q) (Var 1) (Var 2)) (binary (tag q) (Var 3) (Var 2));
 premises:=[query (Var 0) (Var 1) (Var 3)];guards:=[]|} 1.
Definition right_rule q:=Rule {|head:=query (Var 0) (binary (tag q) (Var 1) (Var 2)) (binary (tag q) (Var 1) (Var 3));
 premises:=[query (next q (Var 0)) (Var 2) (Var 3)];guards:=[]|} 1.
Definition program:=[beta_rule;left_rule PiNode;right_rule PiNode;left_rule LamNode;right_rule LamNode;left_rule AppNode;right_rule AppNode].
Definition model V R m T:=least (operator program (shift_term V) (shift_term R) (shift_term m)) T (Succ V).
Definition fact V T n t u:=ArithmeticCheckerFacts.fact T (Succ V) Context [n;t;u].
Lemma query_rename n t u f : rename_term f (query n t u)=query (rename_term f n) (rename_term f t) (rename_term f u).
Proof. unfold query;rewrite invoke_rename;reflexivity. Qed.
Lemma query_subst n t u f : subst_term f (query n t u)=query (subst_term f n) (subst_term f t) (subst_term f u).
Proof. unfold query;rewrite invoke_subst;reflexivity. Qed.
Lemma model_bounded V R m T : bounded (model V R m T).
Proof. apply least_bounded,operator_bounded. Qed.
Lemma model_rename V R m T f : rename_formula f (model V R m T)=model (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f T).
Proof. unfold model;rewrite least_rename,operator_rename;reflexivity. Qed.
Lemma model_subst V R m T f : subst_formula f (model V R m T)=model (subst_term f V) (subst_term f R) (subst_term f m) (subst_term f T).
Proof. unfold model;rewrite least_subst,relative_operator_subst;reflexivity. Qed.
Lemma fact_bounded V T n t u : bounded (fact V T n t u).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Lemma fact_rename V T n t u f : rename_formula f (fact V T n t u)=fact (rename_term f V) (rename_term f T) (rename_term f n) (rename_term f t) (rename_term f u).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma fact_subst V T n t u f : subst_formula f (fact V T n t u)=fact (subst_term f V) (subst_term f T) (subst_term f n) (subst_term f t) (subst_term f u).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma beta_size : local_count (body beta_rule)=5.
Proof. reflexivity. Qed.
Lemma left_size q : local_count (body (left_rule q))=4.
Proof. destruct q;reflexivity. Qed.
Lemma right_size q : local_count (body (right_rule q))=4.
Proof. destruct q;reflexivity. Qed.
Definition exists_model G V R m : derives G (BEx (capacity (Succ V)) (model (shift_term V) (shift_term R) (shift_term m) (Var 0))).
Proof. pose proof (ArithmeticFiniteLeastRelation.construct_least G (operator program (shift_term V) (shift_term R) (shift_term m)) (Succ V) (operator_bounded _ _ _ _)) as H.
 unfold ArithmeticPositiveActions.insert in H;rewrite operator_rename in H;exact H. Defined.
Definition cases G V R m T n t u A (D:branches program G V R m T (Succ V) (query n t u) A)
 (HM:derives G (model V R m T)) (HF:derives G (fact V T n t u)) : derives G A.
Proof. eapply run;[exact D|eapply member_instance;[exact HM|eapply and_left;exact HF|eapply and_right;exact HF]]. Defined.
Definition query_field G V n t u i (HB:derives G (Le (query n t u) V)) : derives G (Le (nth i [n;t;u] Zero) V).
Proof. eapply transitive;[exact (call_field G Context [n;t;u] i)|exact HB]. Defined.
Definition beta G V R m T n ann body arg u (HM:derives G (model V R m T))
 (HS:derives G (ArithmeticCheckerFacts.fact R m Substitute [Zero;arg;body;u]))
 (HB:derives G (Le (query n (ArithmeticBetaPrefix.redex ann body arg) u) V)) : derives G (fact V T n (ArithmeticBetaPrefix.redex ann body arg) u).
Proof.
 pose proof (query_field G V n (ArithmeticBetaPrefix.redex ann body arg) u 1 HB) as BR.
 assert (BL:derives G (Le (binary TLam ann body) V)) by (eapply transitive;[apply forget_successor,first_bound|exact BR]).
 eapply (ArithmeticRelativeHornConstruction.instance G program beta_rule 0 V R m T (Succ V) (fun i=>match i with 0=>n|1=>ann|2=>body|3=>arg|_=>u end) (query n (ArithmeticBetaPrefix.redex ann body arg) u));
 [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity| |apply successor_monotone;exact HB].
 - intros [|[|[|[|[|k]]]]] HK;try (cbn in HK;exfalso;lia);cbn.
   + exact (query_field G V n (ArithmeticBetaPrefix.redex ann body arg) u 0 HB).
   + eapply transitive;[apply forget_successor,first_bound|exact BL].
   + eapply transitive;[apply forget_successor,second_bound|exact BL].
   + eapply transitive;[apply forget_successor,second_bound|exact BR].
   + exact (query_field G V n (ArithmeticBetaPrefix.redex ann body arg) u 2 HB).
 - change (derives G (And (inst (invoke Substitute [Zero;arg;body;u]) (predicate R m)) (Eq Zero Zero)));rewrite predicate_inst;apply and_intro;[exact HS|apply eq_reflexivity].
Defined.
Definition left G q V R m T n a b c (HM:derives G (model V R m T))
 (HS:derives G (fact V T (n) a c))
 (HB:derives G (Le (query n (binary (tag q) a b) (binary (tag q) c b)) V)) : derives G (fact V T n (binary (tag q) a b) (binary (tag q) c b)).
Proof.
 pose proof (query_field G V n (binary (tag q) a b) (binary (tag q) c b) 1 HB) as BS.
 pose proof (query_field G V n (binary (tag q) a b) (binary (tag q) c b) 2 HB) as BT.
 eapply (ArithmeticRelativeHornConstruction.instance G program (left_rule q) (match q with PiNode=>1|LamNode=>3|AppNode=>5 end) V R m T (Succ V) (fun i=>match i with 0=>n|1=>a|2=>b|_=>c end) (query n (binary (tag q) a b) (binary (tag q) c b)));
 [destruct q;reflexivity|exact HM| |destruct q;apply eq_reflexivity|destruct q;apply eq_reflexivity| |destruct q;apply eq_reflexivity|apply successor_monotone;exact HB].
 - intros [|[|[|[|k]]]] HK;try (destruct q;cbn in HK;exfalso;lia);cbn.
   + exact (query_field G V n (binary (tag q) a b) (binary (tag q) c b) 0 HB).
   + eapply transitive;[apply forget_successor,first_bound|exact BS].
   + eapply transitive;[apply forget_successor,second_bound|exact BS].
   + eapply transitive;[apply forget_successor,first_bound|exact BT].
 - destruct q;match type of HS with derives _ (fact _ _ ?nn ?ss ?tt)=>change (derives G (And (inst (query nn ss tt) (predicate T (Succ V))) (Eq Zero Zero))) end;rewrite predicate_inst. all: apply and_intro;[exact HS|apply eq_reflexivity].
Defined.
Definition right G q V R m T n a b c (HM:derives G (model V R m T))
 (HS:derives G (fact V T (next q n) b c))
 (HB:derives G (Le (query n (binary (tag q) a b) (binary (tag q) a c)) V)) : derives G (fact V T n (binary (tag q) a b) (binary (tag q) a c)).
Proof.
 pose proof (query_field G V n (binary (tag q) a b) (binary (tag q) a c) 1 HB) as BS.
 pose proof (query_field G V n (binary (tag q) a b) (binary (tag q) a c) 2 HB) as BT.
 eapply (ArithmeticRelativeHornConstruction.instance G program (right_rule q) (match q with PiNode=>2|LamNode=>4|AppNode=>6 end) V R m T (Succ V) (fun i=>match i with 0=>n|1=>a|2=>b|_=>c end) (query n (binary (tag q) a b) (binary (tag q) a c)));
 [destruct q;reflexivity|exact HM| |destruct q;apply eq_reflexivity|destruct q;apply eq_reflexivity| |destruct q;apply eq_reflexivity|apply successor_monotone;exact HB].
 - intros [|[|[|[|k]]]] HK;try (destruct q;cbn in HK;exfalso;lia);cbn.
   + exact (query_field G V n (binary (tag q) a b) (binary (tag q) a c) 0 HB).
   + eapply transitive;[apply forget_successor,first_bound|exact BS].
   + eapply transitive;[apply forget_successor,second_bound|exact BS].
   + eapply transitive;[apply forget_successor,second_bound|exact BT].
 - destruct q;match type of HS with derives _ (fact _ _ ?nn ?ss ?tt)=>change (derives G (And (inst (query nn ss tt) (predicate T (Succ V))) (Eq Zero Zero))) end;rewrite predicate_inst. all: apply and_intro;[exact HS|apply eq_reflexivity].
Defined.

End ArithmeticOriginalStepProgram.
