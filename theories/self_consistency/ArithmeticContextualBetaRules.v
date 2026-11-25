(** Original beta contraction and unrestricted application congruence in the finite contextual relation. The local expression bound covers each clause without bounds on a computed proof. *)
From Stdlib Require Import Lists.List Lia Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticTermTowerBounds ArithmeticCheckerFacts
 ArithmeticCheckerProgram ArithmeticNormalizedProgram ArithmeticWorkerBodyParallelProgram ArithmeticContextualBeta ArithmeticCallBounds ArithmeticSuccessorDeductions
 ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornConstruction ArithmeticRelativeHornActions ArithmeticHornProofs ArithmeticClauseInvariant ArithmeticLocalAssignments.
Module ArithmeticContextualBetaRules.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticLocalAssignments.ArithmeticLocalAssignments.
Local Abbreviation query:=ArithmeticWorkerBodyParallelProgram.query.
Local Abbreviation reach:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation model:=ArithmeticContextualBeta.model.
Definition app G V R m T d Z n f u g v (M:derives G (model V R m T d Z)) (F:derives G (reach V Z n f g)) (U:derives G (reach V Z n u v))
 (B:derives G (Le (query n (binary TApp f u) (binary TApp g v)) V)):derives G (reach V Z n (binary TApp f u) (binary TApp g v)).
Proof.
 eapply ArithmeticContextualBeta.extra_rule;[exact M|exact B|];eapply (ArithmeticRelativeHornConstruction.select_rule 2 ArithmeticContextualBeta.extra ArithmeticContextualBeta.apply_rule);[reflexivity|].
 eapply (ArithmeticRelativeHornConstruction.rule_instance _ _ _ _ _ _ _ (fun i=>match i with 0=>n|1=>f|2=>u|3=>g|_=>v end));[|apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity].
 - intros [|[|[|[|[|i]]]]] I;[exact (reflects _ _ _ (field_bound G Z (Succ V) Context [n;f;g] 0 F))|exact (reflects _ _ _ (field_bound G Z (Succ V) Context [n;f;g] 1 F))|
 exact (reflects _ _ _ (field_bound G Z (Succ V) Context [n;u;v] 1 U))|exact (reflects _ _ _ (field_bound G Z (Succ V) Context [n;f;g] 2 F))|exact (reflects _ _ _ (field_bound G Z (Succ V) Context [n;u;v] 2 U))|cbn in I;lia].
 - change (derives G (And (inst (query n f g) (ArithmeticHornInstanceSyntax.predicate Z (Succ V))) (And (inst (query n u v) (ArithmeticHornInstanceSyntax.predicate Z (Succ V))) (Eq Zero Zero)))).
   rewrite !ArithmeticHornInstanceSyntax.predicate_inst;apply and_intro;[exact F|apply and_intro;[exact U|apply eq_reflexivity]].
Defined.
Definition budget V:=ArithmeticTermTowerBounds.iterate 160 V.
Definition slice k i:=if Nat.ltb i k then Var i else Zero.
Lemma slice_id k x:term_bound x<=k->subst_term (slice k) x=x.
Proof. induction x;cbn [term_bound subst_term];intro B;try reflexivity.
 - unfold slice;destruct (Nat.ltb_spec n k);[reflexivity|lia].
 - rewrite IHx by lia;reflexivity.
 - rewrite IHx1,IHx2 by lia;reflexivity.
 - rewrite IHx1,IHx2 by lia;reflexivity.
 - rewrite IHx by lia;reflexivity.
Qed.
Definition local_bound k G V W x (S:term_bound x<=k) (L:ArithmeticTermTowerBounds.height x<=160)
 (H:derives G (Le (budget V) W)):derives (ArithmeticBoundedQuantifierBlocks.context k V G) (Le x (up k W)).
Proof.
 assert (B:forall i,derives (ArithmeticBoundedQuantifierBlocks.context k V G) (Le (slice k i) (up k V))).
 {intro i;unfold slice;destruct (i <? k) eqn:K;[apply ArithmeticClauseAssignments.variable_bound,Nat.ltb_lt;exact K|apply ArithmeticOrderDeductions.zero]. }
 pose proof (ArithmeticTermTowerBounds.expression_bound x _ (slice k) (up k V) B) as D;rewrite slice_id in D by exact S.
 eapply transitive;[exact D|];eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone;exact L|].
 pose proof (ArithmeticBoundedQuantifierBlocks.push k V G _ H) as F;unfold ArithmeticQuantifierBlocks.raise,budget in F;cbn [rename_formula] in F;rewrite ArithmeticTermTowerBounds.iterate_rename in F;exact F.
Defined.
End ArithmeticContextualBetaRules.
Print Assumptions ArithmeticContextualBetaRules.app.
Print Assumptions ArithmeticContextualBetaRules.local_bound.
