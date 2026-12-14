(** Deterministic normal-order step graph using the EXISTING WeakTarget and Normal/AtomicNormal relations. Four pure non-lambda shape clauses guard application. No normal-form definition is duplicated; model existence does not imply source coverage or normalization. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHornProofs ArithmeticHornModelSubstitution ArithmeticFiniteComprehension ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornConstruction ArithmeticHornInstanceSyntax ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation ArithmeticLeastModelSubstitution ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases ArithmeticScopeConstructors.
Module ArithmeticNormalStepProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHornProofs.ArithmeticHornProofs ArithmeticLeastModelSubstitution.ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases.

Inductive operation:=Step|NonLambda.
Definition slot op:=match op with Step=>Context|NonLambda=>Natural end.
Definition query op xs:=invoke (slot op) xs.
Definition weak_rule:=Rule {|head:=query Step [Var 0;Var 1;Var 3];
 premises:=[ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [Var 0;Var 1;Var 2;Var 3]];guards:=[]|} 0.
Definition left_rule q:=Rule {|head:=query Step [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 2)];
 premises:=query Step [Var 0;Var 1;Var 3]::(match q with AppNode=>[query NonLambda [Var 1]]|_=>[] end);guards:=[]|} (match q with AppNode=>2|_=>1 end).
Definition right_rule q:=Rule {|head:=query Step [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 1) (Var 3)];
 premises:=[query Step [next q (Var 0);Var 2;Var 3];
 ArithmeticNormalizedProgram.query (normal_op (first_normal q)) [Var 0;Var 1]];guards:=[]|} 1.
Definition nonlambda_leaf variable:=Rule {|head:=query NonLambda [unary (leaf_tag variable) (Var 0)];premises:=[];guards:=[]|} 0.
Definition nonlambda_tag (application:bool):=if application then TApp else TPi.
Definition nonlambda_node application:=Rule {|head:=query NonLambda [binary (nonlambda_tag application) (Var 0) (Var 1)];premises:=[];guards:=[]|} 0.
Definition selected op:=match op with
|Step=>[weak_rule;left_rule PiNode;right_rule PiNode;left_rule LamNode;right_rule LamNode;left_rule AppNode;right_rule AppNode]
|NonLambda=>[nonlambda_leaf false;nonlambda_leaf true;nonlambda_node false;nonlambda_node true] end.
Definition program:=selected Step++selected NonLambda.
Definition model V N m T:=least (operator program (shift_term V) (shift_term N) (shift_term m)) T (Succ V).
Definition fact V T op xs:=ArithmeticCheckerFacts.fact T (Succ V) (slot op) xs.
Lemma query_rename op xs f : rename_term f (query op xs)=query op (map (rename_term f) xs).
Proof. unfold query;apply invoke_rename. Qed.
Lemma query_subst op xs f : subst_term f (query op xs)=query op (map (subst_term f) xs).
Proof. unfold query;apply invoke_subst. Qed.
Lemma model_bounded V N m T : bounded (model V N m T).
Proof. apply least_bounded,operator_bounded. Qed.
Lemma model_rename V N m T f : rename_formula f (model V N m T)=model (rename_term f V) (rename_term f N) (rename_term f m) (rename_term f T).
Proof. unfold model;rewrite least_rename,operator_rename;reflexivity. Qed.
Lemma model_subst V N m T f : subst_formula f (model V N m T)=model (subst_term f V) (subst_term f N) (subst_term f m) (subst_term f T).
Proof. unfold model;rewrite least_subst,relative_operator_subst;reflexivity. Qed.
Lemma fact_bounded V T op xs : bounded (fact V T op xs).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Lemma fact_rename V T op xs f : rename_formula f (fact V T op xs)=fact (rename_term f V) (rename_term f T) op (map (rename_term f) xs).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma fact_subst V T op xs f : subst_formula f (fact V T op xs)=fact (subst_term f V) (subst_term f T) op (map (subst_term f) xs).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma weak_size : local_count (body weak_rule)=4.
Proof. reflexivity. Qed.
Lemma left_size q : local_count (body (left_rule q))=4.
Proof. destruct q;reflexivity. Qed.
Lemma right_size q : local_count (body (right_rule q))=4.
Proof. destruct q;reflexivity. Qed.
Lemma leaf_size variable : local_count (body (nonlambda_leaf variable))=1.
Proof. destruct variable;reflexivity. Qed.
Lemma node_size application : local_count (body (nonlambda_node application))=2.
Proof. destruct application;reflexivity. Qed.
Definition exists_model G V N m : derives G (BEx (capacity (Succ V)) (model (shift_term V) (shift_term N) (shift_term m) (Var 0))).
Proof. pose proof (ArithmeticFiniteLeastRelation.construct_least G (operator program (shift_term V) (shift_term N) (shift_term m)) (Succ V) (operator_bounded _ _ _ _)) as H.
 unfold ArithmeticPositiveActions.insert in H;rewrite operator_rename in H;exact H. Defined.
Definition selection op : plan (slot op) program (selected op).
Proof. destruct op;unfold program,selected;cbn [List.app];ArithmeticNormalizedFacts.build_selection. Defined.
Definition invert G V N m T op xs (HM:derives G (model V N m T)) (HF:derives G (fact V T op xs)) :
 derives G (program_at (selected op) V N m T (Succ V) (query op xs)).
Proof. eapply prune;[apply selection|]. eapply member_instance;[exact HM|eapply and_left;exact HF|eapply and_right;exact HF]. Defined.
Definition cases G V N m T op xs A (D:branches (selected op) G V N m T (Succ V) (query op xs) A)
 (HM:derives G (model V N m T)) (HF:derives G (fact V T op xs)) : derives G A.
Proof. eapply run;[exact D|eapply invert;[exact HM|exact HF]]. Defined.
Definition left_guard q V T a:=match q with AppNode=>fact V T NonLambda [a]|_=>Eq Zero Zero end.
Lemma left_guard_bounded q V T a : bounded (left_guard q V T a).
Proof. destruct q;[apply bounded_eq|apply bounded_eq|apply fact_bounded]. Qed.
Lemma left_guard_rename q V T a f : rename_formula f (left_guard q V T a)=left_guard q (rename_term f V) (rename_term f T) (rename_term f a).
Proof. destruct q;try reflexivity;unfold left_guard;rewrite fact_rename;reflexivity. Qed.
Lemma left_guard_subst q V T a f : subst_formula f (left_guard q V T a)=left_guard q (subst_term f V) (subst_term f T) (subst_term f a).
Proof. destruct q;try reflexivity;unfold left_guard;rewrite fact_subst;reflexivity. Qed.

End ArithmeticNormalStepProgram.
