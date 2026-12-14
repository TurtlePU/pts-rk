(** Inspect an actual substitution request at its original ranked occurrence.
    Both child requests can use the substitution theorem already proved
    by bounded induction, independently of the parent observation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankedSubstitutionSyntax
 ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionRequest ArithmeticRankedSubstitution ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticStampCopyInspection.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation res:=ArithmeticRankedSubstitutionFrame.resources.
Local Abbreviation req:=ArithmeticRankedSubstitutionRequest.request.
Local Abbreviation input:=ArithmeticRankedSubstitutionSyntax.input.
Local Abbreviation action:=ArithmeticRankedSubstitutionSyntax.action.
Definition child G p d n t l g h (M:derives G (model_at p))(R:res G p)(A:derives G (entry p d n t l g h)):derives G (action p d n t l g h).
Proof. eapply (ArithmeticRankedOccurrenceInduction.run G ArithmeticRankedSubstitutionSyntax.motive p d n t l g h);[exact M|intros J f mv;exact (ArithmeticRankedSubstitution.local J (ren f p)(ArithmeticRankedSubstitutionFrame.lift G p J f mv R))|exact A]. Qed.
Definition mapped G p r s (M:derives G (model_at p))(R:res G p)(A:data G r p s):ArithmeticRankedOccurrenceInduction.mapped G ArithmeticRankedSubstitutionSyntax.motive r p s.
Proof. destruct r as [v|v|v];[exact tt|destruct A as [f a];split|destruct A as [f a];split];
 first [exact (child _ p _ _ _ _ _ _ M R f)|exact (child _ p _ _ _ _ _ _ M R a)]. Qed.
Theorem observe G p d n t l g h k j m x u Z (M:derives G (model_at p))(R:res G p)(A:derives G (entry p d n t l g h))
 (I:derives G (input p d n t l k j m x u))
 (go:forall J f tag s,ext G J f->req J (ren f p) tag s (rn f k)(rn f j)(rn f m)(rn f x)(rn f u)->
 derives J (Eq (source tag s)(rn f t))->derives J (Eq (stamp tag s)(rn f l))->derives J (Eq (grade tag s)(rn f g))->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply (invert G p d n t l g h);[exact M|exact A|];intros J f mv tag s bounds ed en et el eg eh tests rows.
 pose (q:=ren f p);pose (rr:=ArithmeticRankedSubstitutionFrame.lift G p J f mv R);pose proof (ArithmeticRankedOccurrenceInduction.lift_model G p J f mv M) as mm.
 pose proof (mv _ A) as aa;unfold entry in aa;rewrite fact_rename in aa.
 assert (state:ArithmeticRankedSubstitutionFrame.state J q tag s).
 { constructor;[exact rr|exact bounds|exact tests| |exact rows|exact (mapped J q tag s mm rr rows)].
   eapply ArithmeticFactTransport.transport;[|exact aa];repeat first [split|exact tt|apply symmetry;assumption]. }
 pose proof (mv _ I) as ii;rewrite ArithmeticRankedSubstitutionSyntax.input_rename in ii.
 eapply (go J f tag s mv);[eapply ArithmeticRankedSubstitution.align;[exact state|exact ii|exact ed|exact en|exact et|exact el]|exact et|exact el|exact eg].
Qed.
End ArithmeticStampCopyInspection.
Print Assumptions ArithmeticStampCopyInspection.observe.
