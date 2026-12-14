(** A substituted variable, or a weakened expression with its binder
    restored, is already normal at the first contractum. Thus the endpoint
    of the actual residual history is determined at every replay length. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticArgumentPruning ArithmeticSubstitutionVariableValues ArithmeticOperationLeaves
 ArithmeticShiftCancellation ArithmeticOriginalModelExistence ArithmeticModelCarrier ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticTypedSourceParallelContractum ArithmeticParallelNormalEndpoint
 ArithmeticFusedZeroFrameWitnesses ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticSelectedSubstitutionLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation contracted:=ArithmeticParallelPassViewSyntax.contracted.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Ltac carry m H law:=let h:=fresh in pose proof (m _ H) as h;rewrite law in h;exact h.
Definition pinned G P q n t x v L r u (M:derives G (conditions P)) (Q:derives G (frame q)) (V:derives G (normal P n v))
 (H:derives G (next q n t x L r u))
 (compute:forall J f y,move G J f->derives J (contracted (ren f q)(rn f t)(rn f x) y)->derives J (Eq y (rn f v))):
 derives G (Eq u v).
Proof.
 eapply ex_elim;[exact H|];cbn [shift_formula rename_formula].
 match goal with |-derives (?A::?K) _=>pose proof (ArithmeticSourceModelWitnesses.under_binder G A) as m;pose proof (here K A) as h end.
 pose proof (and_right _ _ _ (and_right _ _ _ h)) as both.
 pose proof (compute _ S (Var 0) m (and_left _ _ _ both)) as E.
 pose proof (m _ V) as nv;rewrite normal_rename in nv.
 eapply transitivity;[eapply (ArithmeticParallelNormalEndpoint.from_normal _ (rename_parameters S P) (ren S q));[carry m M conditions_rename|carry m Q ArithmeticParallelPassObservation.frame_rename| |eapply and_right;exact both]|exact E].
 eapply ArithmeticFactTransport.transport;[|exact nv];split;[apply eq_reflexivity|split;[apply symmetry;exact E|exact tt]].
Defined.
Definition selected_cross G B R W T a x y (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (N:derives G (fact R (Succ B) Natural [a;Zero])) (H:derives G (fact T (Succ W) Substitute [Zero;x;unary TVar a;y])):derives G (Eq y x).
Proof.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (Add B W) (Succ(Add B W)))|].
 match goal with |-derives (?A::?K) _=>pose proof (ArithmeticSourceModelWitnesses.under_binder G A) as m;pose proof (and_right _ _ _ (here K A)) as big end.
 cbn [shift_formula rename_formula];eapply (ArithmeticSubstitutionVariableValues.selected_value _ _ (Var 0) Zero (rn S x)(rn S a));[exact big| |].
 - eapply ArithmeticModelCarrier.original_fact;[apply ArithmeticAdditionCancellation.extend_right|carry m MR model_rename|exact big|carry m N fact_rename].
 - eapply ArithmeticModelCarrier.original_fact;[apply ArithmeticDigitBounds.extend_left|carry m MT model_rename|exact big|].
   pose proof (m _ H) as h;rewrite fact_rename in h;cbn [map rename_term] in h;rewrite ArithmeticArgumentPruning.unary_rename in h;exact h.
Defined.
Theorem selected G P q n a x L r u (M:derives G (conditions P)) (Q:derives G (frame q))
 (N:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;Zero])) (X:derives G (normal P n x)) (H:derives G (next q n (unary TVar a) x L r u)):derives G (Eq u x).
Proof.
 eapply pinned;[exact M|exact Q|exact X|exact H|];intros J f y m h;rewrite ArithmeticArgumentPruning.unary_rename in h.
 pose proof (m _ M) as mm;rewrite conditions_rename in mm;pose proof (m _ Q) as qq;rewrite ArithmeticParallelPassObservation.frame_rename in qq.
 eapply selected_cross;[exact (original_model _ _ mm)|exact (and_left _ _ _ qq)|carry m N fact_rename|exact h].
Qed.
Theorem weakened G P q n A C x L r z (M:derives G (conditions P)) (Q:derives G (frame q)) (NA:derives G (normal P n A))
 (S0:derives G (fact (syntax_table P) (Succ(syntax_bound P)) Shift [Zero;A;C])) (H:derives G (next q n C x L r z)):derives G (Eq z A).
Proof.
 eapply pinned;[exact M|exact Q|exact NA|exact H|];intros J f y m h.
 pose proof (m _ M) as mm;rewrite conditions_rename in mm;pose proof (m _ Q) as qq;rewrite ArithmeticParallelPassObservation.frame_rename in qq.
 eapply ArithmeticShiftCancellation.cross_model;[exact (original_model _ _ mm)|exact (and_left _ _ _ qq)|carry m S0 fact_rename|exact h].
Qed.
Theorem sort G P q n a x L r u (M:derives G (conditions P)) (Q:derives G (frame q)) (F:derives G (normal P n (unary TSort a)))
 (H:derives G (next q n (unary TSort a) x L r u)):derives G (Eq u (unary TSort a)).
Proof.
 eapply pinned;[exact M|exact Q|exact F|exact H|];intros J f y m h;rewrite ArithmeticArgumentPruning.unary_rename in h|-*.
 pose proof (m _ Q) as qq;rewrite ArithmeticParallelPassObservation.frame_rename in qq.
 eapply ArithmeticOperationLeaves.substitution_sort_value;[exact (and_left _ _ _ qq)|exact h].
Qed.
End ArithmeticSelectedSubstitutionLeaves.
Print Assumptions ArithmeticSelectedSubstitutionLeaves.selected.
Print Assumptions ArithmeticSelectedSubstitutionLeaves.weakened.
Print Assumptions ArithmeticSelectedSubstitutionLeaves.sort.
