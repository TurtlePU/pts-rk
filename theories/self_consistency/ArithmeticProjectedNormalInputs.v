(** Obtain scope and a fresh paid history for a source subterm and a
    replacement from their normal judgments, allowing unrelated observers. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax ArithmeticFormulaActions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticAuxiliaryScope ArithmeticTypedSourceTransfer ArithmeticSourceModelWitnesses
 ArithmeticProjectedNestedHistories ArithmeticProjectedRawInput ArithmeticProjectedSweepWindow ArithmeticProjectedSweepTerms ArithmeticParallelPassBounds
 ArithmeticTermTowerBounds ArithmeticSourceStageSelection ArithmeticSourceLocations.
Module ArithmeticProjectedNormalInputs.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation nrm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation models:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation scoped:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation paid:=ArithmeticProjectedSweepWindow.paid.
Local Abbreviation start:=ArithmeticProjectedSweepWindow.source.
Local Abbreviation final:=ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation value:=ArithmeticProjectedRawInput.value.
Local Abbreviation trace:=ArithmeticProjectedSweepTerms.result.
Definition box P n t:=Add (syntax_bound P)(invoke Scope [n;t]).
Lemma box_ren P n t g:rn g (box P n t)=box (rename_parameters g P)(rn g n)(rn g t).
Proof. unfold box;cbn [rename_term];rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Definition from_normal G P n t W R (M:derives G (models P)) (F:derives G (nrm P n t))
 (O:derives G (model W R (Succ W))) (C:derives G (Le (box P n t) W)):scoped G n t.
Proof.
 exists W,R;split;[exact O|]. eapply (ArithmeticAuxiliaryScope.normal_scope G true (normal_bound P)(syntax_bound P) W (syntax_table P)(normal_table P) R);
 [eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact C]|eapply and_left;exact M|exact O|
 eapply and_right;exact M|exact F|eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact C]].
Defined.
Definition with_inputs G P Q n x t X (M:derives G (models P)) (N:derives G (models Q)) (T:derives G (nrm P (Succ n) t)) (A:derives G (nrm Q n x))
 (go:forall J f,ext G J f->scoped J (rn f n)(rn f x)->scoped J (Succ (rn f n))(rn f t)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticProjectedRawInput.fresh G (Add (box P (Succ n) t)(box Q n x)));intros J f R m mm.
 change (derives J (model (Add (rn f (box P (Succ n) t))(rn f (box Q n x))) R
  (Succ (Add (rn f (box P (Succ n) t))(rn f (box Q n x)))))) in mm;rewrite !box_ren in mm.
 eapply (go _ f m);[eapply (from_normal _ (rename_parameters f Q))|eapply (from_normal _ (rename_parameters f P))];first
 [pose proof (m _ M) as a;rewrite ArithmeticTypedSourceTransfer.models_rename in a;exact a|
 pose proof (m _ N) as a;rewrite ArithmeticTypedSourceTransfer.models_rename in a;exact a|
 pose proof (m _ A) as a;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in a;exact a|
 pose proof (m _ T) as a;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in a;exact a|exact mm|apply ArithmeticDigitBounds.extend_left|apply ArithmeticAdditionCancellation.extend_right].
Qed.
End ArithmeticProjectedNormalInputs.
Print Assumptions ArithmeticProjectedNormalInputs.with_inputs.
