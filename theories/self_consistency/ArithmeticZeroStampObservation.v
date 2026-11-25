(** A stored zero-cap decoration supplies normality in a full checker chosen
    in EA. The normalization observer can be used by any subsequent readback
    construction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionOrder ArithmeticStructuralCallBounds ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticNormalCarrier ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticNormalizedModelExistence ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticRelativeModelCarrier
 ArithmeticFiniteSetActions ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseAssignments
 ArithmeticFusedZeroFrameWitnesses ArithmeticSourceModelWitnesses ArithmeticTypedModelSyntax ArithmeticRankedRedexZero ArithmeticRankedRedexZeroSyntax ArithmeticRankedRedexProgram
 ArithmeticTypedContractumInitialization ArithmeticContractumStampStore.
Module ArithmeticZeroStampObservation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticContractumStampStore.ArithmeticContractumStampStore.
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation limit:=ArithmeticNormalCarrier.limit.
Local Abbreviation norm:=ArithmeticNormalizedFacts.model.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rn:=rename_term.
Local Abbreviation certified:=ArithmeticTypedContractumInitialization.certified.
Definition slots (V Z W R B T:term) (i:nat):=match i with 0=>V|1=>Z|2=>R|3=>Succ W|6=>limit B|_=>T end.
Definition bound G R S (B:derives G (Le R S)):derives G (Le (limit R) (limit S)).
Proof. unfold limit,ArithmeticNormalizedProgram.query;apply ArithmeticAdditionOrder.monotone;repeat apply ArithmeticStructuralCallBounds.pair_monotone;first [exact B|apply reflexive]. Defined.
Definition project G P B W R n t g V Z l h T (M:derives G (conditions P)) (MR:derives G (raw W R (Succ W)))
 (MT:derives G (norm (limit B) R (Succ W) T (Succ (limit B)))) (SX:derives G (Le W (syntax_bound P))) (NX:derives G (Le (limit B) (normal_bound P)))
 (HV:derives G (Le V B)) (E:derives G (row W R Zero n t g V Z l h)):derives G (normal P n t).
Proof. eapply (ArithmeticRelativeModelCarrier.two_model_fact _ (limit B) (normal_bound P) W (syntax_bound P) R (syntax_table P) T (normal_table P) ArithmeticNormalizedProgram.Normal [n;t]);
 [exact NX|exact SX|exact MR|exact (original_model _ _ M)|exact MT|exact (normal_model _ _ M)|].
 eapply (ArithmeticRankedRedexZero.normal _ (slots V Z W R B T) n t l g h);[apply and_intro;[eapply and_left;exact E|apply and_intro;[exact MT|exact (bound _ _ _ HV)]]|eapply and_right;exact E].
Defined.
Definition unpack G P B W R n t g T (M:derives G (conditions P)) (MR:derives G (raw W R (Succ W)))
 (MT:derives G (norm (limit B) R (Succ W) T (Succ (limit B)))) (SX:derives G (Le W (syntax_bound P))) (NX:derives G (Le (limit B) (normal_bound P)))
 (E:derives G (stored B W R Zero n t g)):derives G (normal P n t).
Proof. eapply (eliminate 4 B);[|exact E];unfold raise;rewrite normal_rename.
 match goal with |-derives (?D::?J) _=>pose (m:=ArithmeticFusedZeroFrameWitnesses.raised 4 B G D);pose proof (here J D) as e end.
 set (f:=fun i=>4+i);eapply (project _ (rename_parameters f P) (up 4 B) (up 4 W) (up 4 R) (up 4 n) (up 4 t) (up 4 g) (Var 3) (Var 2) (Var 1) (Var 0) (up 4 T)).
 - pose proof (m _ M) as a;rewrite conditions_rename in a;exact a.
 - pose proof (m _ MR) as a;rewrite ArithmeticCheckerFacts.model_rename in a;exact a.
 - pose proof (m _ MT) as a;rewrite ArithmeticNormalizedFacts.model_rename in a;cbn [rename_term] in a;rewrite !ArithmeticNormalCarrier.limit_rename in a;exact a.
 - exact (m _ SX).
 - pose proof (m _ NX) as a;cbn [rename_formula] in a;rewrite ArithmeticNormalCarrier.limit_rename in a;exact a.
 - apply under;exact (ArithmeticClauseAssignments.variable_bound 4 B G 3 ltac:(repeat constructor)).
 - exact e.
Defined.
Definition from_store G P B W R n t g (M:derives G (conditions P)) (MR:derives G (raw W R (Succ W)))
 (SX:derives G (Le W (syntax_bound P))) (NX:derives G (Le (limit B) (normal_bound P)))
 (E:derives G (stored B W R Zero n t g)):derives G (normal P n t).
Proof. eapply ex_elim;[exact (ArithmeticNormalizedModelExistence.exists_model G (limit B) R (Succ W) (Succ (limit B)))|].
 match goal with |-derives (?D::?J) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G D);pose proof (and_right _ _ _ (here J D)) as z end.
 unfold shift_formula;rewrite normal_rename;unfold shift_term in z;rewrite ArithmeticNormalCarrier.limit_rename in z.
 eapply (unpack _ (rename_parameters S P) (rn S B) (rn S W) (rn S R) (rn S n) (rn S t) (rn S g) (Var 0));
 [pose proof (m _ M) as a;rewrite conditions_rename in a;exact a|pose proof (m _ MR) as a;rewrite ArithmeticCheckerFacts.model_rename in a;exact a|exact z|
 exact (m _ SX)|pose proof (m _ NX) as a;cbn [rename_formula] in a;rewrite ArithmeticNormalCarrier.limit_rename in a;exact a|
 pose proof (m _ E) as a;rewrite stored_ren in a;exact a].
Qed.
Theorem observed G P B W n t g (M:derives G (conditions P)) (SX:derives G (Le W (syntax_bound P))) (NX:derives G (Le (limit B) (normal_bound P)))
 (E:derives G (certified B W Zero n t g)):derives G (normal P n t).
Proof. eapply ex_elim;[exact E|];unfold shift_formula;rewrite normal_rename.
 match goal with |-derives (?D::?J) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G D);pose proof (and_right _ _ _ (here J D)) as z end.
 eapply (from_store _ (rename_parameters S P) (rn S B) (rn S W) (Var 0) (rn S n) (rn S t) (rn S g));[pose proof (m _ M) as a;rewrite conditions_rename in a;exact a|
 eapply and_left;exact z|exact (m _ SX)|pose proof (m _ NX) as a;cbn [rename_formula] in a;rewrite ArithmeticNormalCarrier.limit_rename in a;exact a|eapply and_right;exact z].
Qed.
Theorem fresh G B W n t g A (E:derives G (certified B W Zero n t g)) (use:forall J f P,ext G J f->derives J (conditions P)->
 derives J (normal P (rn f n) (rn f t))->derives J (rename_formula f A)):derives G A.
Proof. eapply (ArithmeticSourceModelWitnesses.with_model G (Add W (limit B)));intros J f R N T U m br bn bt bu md.
 eapply (use J f _ m md);eapply (observed _ _ (rn f B) (rn f W) (rn f n) (rn f t) (rn f g));[exact md|
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticTypedModelSyntax.syntax_cover]|
 eapply transitive;[apply ArithmeticDigitBounds.extend_left|];rewrite <-ArithmeticNormalCarrier.limit_rename;apply ArithmeticTypedModelSyntax.normal_cover|
 pose proof (m _ E) as a;rewrite ArithmeticTypedContractumInitialization.certified_ren in a;exact a].
Qed.
End ArithmeticZeroStampObservation.
Print Assumptions ArithmeticZeroStampObservation.observed.
Print Assumptions ArithmeticZeroStampObservation.fresh.
