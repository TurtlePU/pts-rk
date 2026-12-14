(** The source elaborator can choose the formation of its result. At the
    closed root the canonical Bottom formation fixes its classifier and grade. *)
From Stdlib Require Import List Lia.
From ManuscriptChosenClassifier Require Choice.
From ManuscriptFormationJoin Require TraceEndpoint.
From ManuscriptHeightEquality Require TraceEntry Resources.
From ManuscriptMeasuredBottom Require Canonical Tagged.
From ManuscriptBottomFormation Require Original.
From ManuscriptFormationHeight Require Depth.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptProbeEntry Require ProbeRaw ProbeApplication.
From ManuscriptArithmeticTyping Require HeadFacts GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets.
From ManuscriptObservationCost Require Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticClauseFormula
 ArithmeticTypedSourceTreeViews ArithmeticCheckerFacts ArithmeticAdditionCancellation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation empty := HeadFacts.empty.
Local Abbreviation bottom := ArithmeticTypedSourceTreeViews.bottom_type.

Lemma record G e tags z H K cert s l
 (subject : derives G (TagPackets.ready_formula (e 0) tags (e 8) s l))
 (paired : derives G (CertificateLabels.paired z K z H Zero empty empty cert s l ProbeApplication.bottom (Succ Zero))) :
 derives G (TraceEndpoint.evidence e tags z H K).
Proof.
 pose (typed := and_left _ _ _ paired). pose (label := and_right _ _ _ paired).
 pose (args := fun i => nth i [cert;l;s] Zero).
 eapply (ArithmeticWitnessAssignments.witnesses G 3 _ _ args).
 - intros [|[|[|i]]] inside; try lia.
   + exact (Payment.within _ _ _ _ _ 3 typed).
   + exact (Payment.within _ _ _ _ _ 1 label).
   + exact (Payment.within _ _ _ _ _ 4 typed).
 - unfold CertificateLabels.paired,GradeInduction.typed,CertificateLabels.row.
   cbn [subst_formula]; rewrite TagPackets.formula_sub,!ArithmeticCheckerFacts.fact_subst.
   cbn [map subst_term]; rewrite !ArithmeticLocalAssignments.assign_up; exact (and_intro _ _ _ subject paired).
Qed.

Theorem from_formation G e tags z H K p h a A b g cert s l
 (entry : derives G (TraceEntry.entry e)) (space : derives G (TraceEntry.comparison_room e))
 (selected : derives G (Tagged.pair e tags)) (height : derives G (Depth.tree (e 18) (e 19) p h))
 (fits : derives G (Le h (e 8)))
 (formed : derives G (Faithful.formed (e 0) (e 1) tags (nc 0) empty bottom a p A b g))
 (subject : derives G (TagPackets.ready_formula (e 0) tags (e 8) s l))
 (written : derives G (CertificateLabels.paired z K z H Zero empty empty cert s l A g)) :
 derives G (TraceEndpoint.evidence e tags z H K).
Proof.
 pose (chosen := and_right _ _ _ (and_right _ _ _ selected)).
 pose (comparison := and_right _ _ _ chosen).
 pose (raw := Resources.original G e (and_left _ _ _ (and_right _ _ _ entry))).
 pose (zero_depth := and_left _ _ _ (ProbeRaw.construct G (e 0) (e 1) raw
   (transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ _ _) (Canonical.width _ _ entry)))).
 apply (record G e tags z H K cert s l subject).
 exact (Choice.retarget G e tags h (numeral 4) (nc 0) empty bottom a (nc 1) p Original.proof A b
   ProbeApplication.bottom SubjectTags.zero_sort g (Succ Zero) Zero z K z H empty empty cert s l
   entry space (and_left _ _ _ selected) fits (and_right _ _ _ comparison) height
   (and_left _ _ _ comparison) zero_depth formed (and_left _ _ _ chosen) written).
Qed.
Print Assumptions record.
Print Assumptions from_formation.
