(** Structural simultaneous raw replacement with the literal existing environment lookup and shift clauses. The five source constructors rebuild annotated syntax; application does not normalize. Least-model existence does not assert totality, native coverage or readback preservation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHornProofs ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticFiniteLeastRelation ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases.
Module ArithmeticRawReplacementProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHornProofs.ArithmeticHornProofs ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticLeastModelSubstitution.ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.
Inductive operation:=Get|Map|Replace.
Definition slot op:=match op with Get=>Positive|Map=>Natural|Replace=>Scope end.
Definition query op xs:=invoke (slot op) xs.
Definition get_zero:=ArithmeticHereditaryProgram.get_zero.
Definition get_successor:=ArithmeticHereditaryProgram.get_successor.
Definition shift_empty:=ArithmeticHereditaryProgram.shift_empty.
Definition shift_extension:=ArithmeticHereditaryProgram.shift_extension.
Definition sort_rule:=Rule {|head:=query Replace [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)];
 premises:=[invoke Scope [Var 0;unary TSort (Var 2)]];guards:=[]|} 0.
Definition variable_rule:=Rule {|head:=query Replace [Var 0;Var 1;unary TVar (Var 2);Var 4];
 premises:=[query Get [Var 1;Var 3;Var 4];invoke Natural [Var 2;Var 3]];guards:=[]|} 1.
Definition binder_rule (lam:bool):=Rule {|head:=query Replace [Var 0;Var 1;binary (if lam then TLam else TPi) (Var 2) (Var 3);binary (if lam then TLam else TPi) (Var 4) (Var 5)];
 premises:=[query Replace [Var 0;Var 1;Var 2;Var 4];query Map [Var 1;Var 6];
 query Replace [Succ (Var 0);binary GExtend (Var 6) (unary TVar (nc 0));Var 3;Var 5]];guards:=[]|} 3.
Definition application_rule:=Rule {|head:=query Replace [Var 0;Var 1;binary TApp (Var 2) (Var 3);binary TApp (Var 4) (Var 5)];
 premises:=[query Replace [Var 0;Var 1;Var 2;Var 4];query Replace [Var 0;Var 1;Var 3;Var 5]];guards:=[]|} 2.
Definition selected op:=match op with
|Get=>[get_zero;get_successor]|Map=>[shift_empty;shift_extension]
|Replace=>[sort_rule;variable_rule;binder_rule false;binder_rule true;application_rule] end.
Definition program:=selected Get++selected Map++selected Replace.
Definition model V R m T n:=least (operator program (shift_term V) (shift_term R) (shift_term m)) T n.
Definition fact T n op xs:=ArithmeticCheckerFacts.fact T n (slot op) xs.
Lemma query_rename op xs f : rename_term f (query op xs)=query op (map (rename_term f) xs).
Proof. unfold query;apply invoke_rename. Qed.
Lemma query_subst op xs f : subst_term f (query op xs)=query op (map (subst_term f) xs).
Proof. unfold query;apply invoke_subst. Qed.
Lemma model_rename V R m T n f : rename_formula f (model V R m T n)=model (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f T) (rename_term f n).
Proof. unfold model;rewrite least_rename,operator_rename;reflexivity. Qed.
Lemma model_subst V R m T n f : subst_formula f (model V R m T n)=model (subst_term f V) (subst_term f R) (subst_term f m) (subst_term f T) (subst_term f n).
Proof. unfold model;rewrite least_subst,relative_operator_subst;reflexivity. Qed.
Lemma model_bounded V R m T n : bounded (model V R m T n).
Proof. apply least_bounded,operator_bounded. Qed.
Lemma fact_rename T n op xs f : rename_formula f (fact T n op xs)=fact (rename_term f T) (rename_term f n) op (map (rename_term f) xs).
Proof. apply ArithmeticCheckerFacts.fact_rename. Qed.
Lemma fact_subst T n op xs f : subst_formula f (fact T n op xs)=fact (subst_term f T) (subst_term f n) op (map (subst_term f) xs).
Proof. apply ArithmeticCheckerFacts.fact_subst. Qed.
Lemma fact_bounded T n op xs : bounded (fact T n op xs).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Definition selection op : plan (slot op) program (selected op).
Proof. destruct op;unfold program,selected;cbn [List.app];ArithmeticHereditaryFacts.build_selection. Defined.
Definition cases G op V R m T n xs A
 (D:branches (selected op) G V R m T n (query op xs) A)
 (HM:derives G (model V R m T n)) (HF:derives G (fact T n op xs)) : derives G A.
Proof. eapply run;[exact D|];eapply prune;[apply selection|];eapply member_instance;[exact HM|eapply and_left;exact HF|eapply and_right;exact HF]. Defined.
Definition exists_model G V R m n : derives G (BEx (capacity n) (model (shift_term V) (shift_term R) (shift_term m) (Var 0) (shift_term n))).
Proof. pose proof (ArithmeticFiniteLeastRelation.construct_least G (operator program (shift_term V) (shift_term R) (shift_term m)) n (operator_bounded _ _ _ _)) as D;unfold ArithmeticPositiveActions.insert in D;rewrite operator_rename in D;exact D. Defined.
Lemma shared_get : selected Get=ArithmeticHereditaryProgram.selected ArithmeticHereditaryProgram.EnvGet.
Proof. reflexivity. Qed.
Lemma shared_shift : selected Map=ArithmeticHereditaryProgram.selected ArithmeticHereditaryProgram.EnvShift.
Proof. reflexivity. Qed.
Lemma program_count : length program=9.
Proof. reflexivity. Qed.

End ArithmeticRawReplacementProgram.
