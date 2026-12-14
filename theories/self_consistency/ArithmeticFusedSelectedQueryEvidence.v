(** Bounded evidence installed with the two source tables. It includes
    the previous argument's actual rank row, the typed source context,
    the original domain and the very model of the paired substitution. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornModelSubstitution ArithmeticTypedLiftModelActions
 ArithmeticLeastModelSubstitution ArithmeticBoundedHornOperator ArithmeticRelativeHornSyntax ArithmeticGroundHornSyntax ArithmeticClauseFormula ArithmeticBoundedClauseSyntax
 ArithmeticOffsetContextSyntax ArithmeticContextInsertionSyntax ArithmeticOffsetShiftProgram ArithmeticSelectedDeclarationTransport ArithmeticSelectedStampLeaves
 ArithmeticSelectedStampWitness ArithmeticFusedSelectedSpineTable ArithmeticFusedSelectedQueryStart ArithmeticFusedSelectedQueryCall ArithmeticFusedSelectedQueryAnswer
 ArithmeticFusedSelectedQuerySource ArithmeticOccurrenceCopyDescent ArithmeticFusedSelectedOperandStart.
Module ArithmeticFusedSelectedQueryEvidence.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation chart:=ArithmeticFusedSelectedSpineTable.model. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation op:=ArithmeticFusedSelectedQueryCall.operand.
Local Abbreviation domain:=ArithmeticFusedSelectedQueryAnswer.domain. Local Abbreviation env:=(binary GExtend).
Definition source X (w v:fs) d flag n D A c:=And(ready X)(And(chart X(w 0)(w 1)(w 2))(And(cm(box w))
 (And(op v d(w 3)w flag)(And(domain(obs X)n D A c(w 7))(And(Eq(w 0)(Succ n))(And(Eq(w 1)(env D A))(And(Eq(w 3)n)(Eq(w 4)Zero)))))))).
Local Ltac fixed_model:=apply ArithmeticLeastModelSubstitution.least_bounded;first[
 apply ArithmeticRelativeHornSyntax.operator_bounded|apply ArithmeticBoundedHornOperator.operator_bounded|
 apply ArithmeticOffsetContextSyntax.operator_bounded|apply ArithmeticContextInsertionSyntax.operator_bounded|apply ArithmeticFusedSelectedSpineTable.bound].
Lemma ready_bounded X:bounded(ready X).
Proof.
 unfold ready;apply bounded_and;[apply ArithmeticTypedLiftModelActions.normal_conditions_bounded|].
 repeat first [apply bounded_eq|apply bounded_le|apply bounded_and|solve[fixed_model]|apply ArithmeticHornModelSubstitution.original_model_bounded].
Qed.
Lemma source_bounded X w v d flag n D A c:bounded(source X w v d flag n D A c).
Proof.
 unfold source;apply bounded_and;[apply ready_bounded|].
 repeat first [apply bounded_eq|apply bounded_le|apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and|solve[fixed_model]|apply ArithmeticHornModelSubstitution.original_model_bounded].
Qed.

Definition collect G X w v d flag n D A c (R:derives G(ready X))(T:derives G(chart X(w 0)(w 1)(w 2)))(B:derives G(cm(box w)))
 (P:derives G(op v d(w 3)w flag))(F:derives G(domain(obs X)n D A c(w 7)))
 (sn:w 0=Succ n)(ct:w 1=env D A)(depth:w 3=n)(cut:w 4=Zero):derives G(source X w v d flag n D A c).
Proof. unfold source;repeat first[exact R|exact T|exact B|exact P|exact F|apply and_intro|rewrite sn;apply eq_reflexivity|rewrite ct;apply eq_reflexivity|rewrite depth;apply eq_reflexivity|rewrite cut;apply eq_reflexivity]. Defined.
End ArithmeticFusedSelectedQueryEvidence.
Print Assumptions ArithmeticFusedSelectedQueryEvidence.source_bounded.
