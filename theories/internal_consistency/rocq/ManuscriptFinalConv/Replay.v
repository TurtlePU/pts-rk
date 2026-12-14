(** Inputs at the actual equality and typing slots. The source replay runs
    before every typing digit, even when the equality key exceeds its sibling. *)
From Stdlib Require Import List.
From ManuscriptFinalConv Require Evidence Aligned.
From ManuscriptWholePair Require Request.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptFormationHeight Require Original.
From ManuscriptHeightEquality Require Endpoint TraceEntry Formation Resources AtHeight.
From ManuscriptSourceCoherence Require Untagged UntaggedView SubstituteState.
From ManuscriptUntaggedEquality Require Occurrence OccurrenceRows SourceDigit PriorOccurrence Midpoint.
From ManuscriptFinalChild Require Stage.
From ManuscriptPassSize Require PhaseDigit SourcePhases.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerBodyEnvironment ArithmeticModelCarrier
 ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules ArithmeticArgumentPruning
 ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation rr t op xs:=(fact(t 1)(Succ(t 0))op xs).
Local Abbreviation U:=(unary TSort).
Record data G (t:env) p q z d C n X Y u W R V H:Type:=Data {
 tree:derives G(fact(t 21)(Succ(t 20))Tree[p;ej d C X Y(U u)]);
 decoded:derives G(rr t Natural[d;n]);
 left_scope:derives G(rr t Scope[n;X]);
 right_scope:derives G(rr t Scope[n;Y]);
 equality_cap:le G p(t 8);
 typing_cap:le G q(t 8);
 digit:derives G(Request.stage t q z);
 receiver:derives G(raw W R);
 six:derives G(TypingProgram.model V R(Succ W)H);
 raw_room:le G z W;
 six_room:le G z V
}.
Local Arguments tree {G t p q z d C n X Y u W R V H}.
Local Arguments decoded {G t p q z d C n X Y u W R V H}.
Local Arguments left_scope {G t p q z d C n X Y u W R V H}.
Local Arguments right_scope {G t p q z d C n X Y u W R V H}.
Local Arguments equality_cap {G t p q z d C n X Y u W R V H}.
Local Arguments typing_cap {G t p q z d C n X Y u W R V H}.
Local Arguments digit {G t p q z d C n X Y u W R V H}.
Local Arguments receiver {G t p q z d C n X Y u W R V H}.
Local Arguments six {G t p q z d C n X Y u W R V H}.
Local Arguments raw_room {G t p q z d C n X Y u W R V H}.
Local Arguments six_room {G t p q z d C n X Y u W R V H}.
Definition service:=forall G t tags p q z d C n X Y u W R V H A B i j,
 Agreement.trace G t tags->data G t p q z d C n X Y u W R V H->
 FormationChoice.selected G t tags d C X A i->FormationChoice.selected G t tags d C Y B j->
 derives G(Evidence.packet V H z n A B).
Lemma before G t p q (cap:le G p(t 8)):le G(Occurrence.position t p)(Stage.pos t q).
Proof. eapply transitive;[apply SourceDigit.monotone,ArithmeticSuccessorDeductions.successor_monotone,cap|].
 eapply transitive;[apply PhaseDigit.above_source|apply ArithmeticAdditionCancellation.extend_right]. Qed.
Theorem zero_tags G t tags p q z d C n X Y u W R V H A B
 (world:Agreement.trace G t tags)(site:data G t p q z d C n X Y u W R V H)
 (ltag:derives G(Untagged.row(Occurrence.sites t 0)(t 2)X A))
 (rtag:derives G(Untagged.row(Occurrence.sites t 0)(t 2)Y B)):
 derives G(Evidence.packet V H z n A B).
Proof.
 pose(entry:=Agreement.entry _ _ _ world). pose(md:=and_left _ _ _(and_right _ _ _ entry)).
 pose(old:=Resources.original _ _ md).
 pose(frame0:=and_left _ _ _ entry).
 pose(sz:=Formation.original_width _ _ _ frame0(and_left _ _ _(and_right _ _ _(and_right _ _ _ entry)))).
 pose(copied:=ArithmeticModelCarrier.original_fact G(t 20)(t 0)(t 21)(t 1)_ _ sz(and_left _ _ _ frame0)old(tree site)).
 pose(height:=Original.from_tree _ _ _ _ _ _ _ old(Resources.depth _ _ md)ltac:(do 7 eapply and_right;exact entry)copied).
 eapply(Endpoint.at_height G t p p d C X Y(U u)n _ md copied height(equality_cap site)(decoded site)).
 intros J f y m _ mark edges;rewrite Evidence.moved.
 pose proof(m _ md)as banks;rewrite Resources.data_ren in banks.
 pose proof(m _ (and_left _ _ _ entry))as frame;rewrite PriorOccurrence.frame_ren in frame.
 pose(t':=act f t). pose(fixed:=Resources.fixed _ t' banks).
 pose(first:=and_right _ _ _ fixed). pose(bounds:=and_right _ _ _ first).
 pose(live:=Resources.tower _ _ banks).
 pose(end_fit:=PhaseDigit.typing_fits _ _ _ _ _ _ _ _ _ _ _ _ _ _ frame
   (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (m _ (typing_cap site)))).
 pose proof(m _ (digit site))as stage;rewrite Stage.stage_ren in stage.
 pose(cap:=m _ (equality_cap site)).
 pose(cost:=ArithmeticWorkerBodyEnvironment.digit_order _ _ _ _ _ _ _ _ _ live(before J t' _ (rn f q)cap)end_fit mark stage).
 pose(initial:=ArithmeticWorkerBodyEnvironment.digit_order _ _ _ _ _ _ _ _ _ live
   (SourceDigit.monotone J(t' 15)(t' 10)_ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _(zero J(rn f p))))
   (AtHeight.fits _ _ _ banks(ArithmeticSuccessorDeductions.successor_monotone _ _ _ cap))(and_left _ _ _ first)mark).
 pose(dst:=m _ (receiver site));rewrite model_rename in dst.
 pose(aux:=m _ (six site));rewrite TypingViews.model_ren in aux.
 pose proof(m _ ltag)as L;pose proof(m _ rtag)as R0;rewrite UntaggedView.row_ren in L,R0.
 pose proof(m _ (left_scope site))as ls;pose proof(m _ (right_scope site))as rs;rewrite fact_rename in ls,rs.
 apply(Aligned.from_rows J(t' 0)(t' 1)(Occurrence.sites t')(rn f W)(rn f R)(rn f V)(rn f H)(rn f n)(rn f X)(rn f Y)(rn f A)(rn f B)(rn f z) (Resources.original _ _ banks)
  (and_left _ _ _(and_left _ _ _ fixed))dst aux(and_left _ _ _ bounds)(and_left _ _ _(and_right _ _ _ bounds))).
 - eapply transitive;[exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ bounds)))|].
   exact(transitive _ _ _ _ initial(transitive _ _ _ _ cost(m _ (raw_room site)))).
 - eapply transitive;[exact(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ bounds))))|].
   exact(transitive _ _ _ _ initial(transitive _ _ _ _ cost(m _ (six_room site)))).
 - exact(m _ (raw_room site)).
 - exact(m _ (six_room site)).
 - exact(PriorOccurrence.widen _ _ _ _ _ _ _ edges cost).
 - exact ls.
 - exact rs.
 - unfold Occurrence.sites,act in L|-*;cbn[nth]in L|-*;rewrite SubstituteState.width_ren in L;exact L.
 - unfold Occurrence.sites,act in R0|-*;cbn[nth]in R0|-*;rewrite SubstituteState.width_ren in R0;exact R0.
Qed.
Print Assumptions zero_tags.
