(** Compare an independently supplied raised operand with the full returned
    by the actual weak call, also when the root query uses equality at zero. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticOffsetShiftZero ArithmeticSelectedStampPrefixSupply
 ArithmeticTypingOffsetOperations ArithmeticTypingOffsetModels ArithmeticTypingOffsetParameters
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticCallArguments ArithmeticArgumentPruning ArithmeticModelCarrier.
From SourceInduction Require OriginalPackets.
From ManuscriptCutOffset Require Mixed.
From ManuscriptArithmeticDecoration Require TagInduction TagInductionRules TagPackets Storage SubjectTags.
From ManuscriptSourceSix Require TaggerFunction.
From ManuscriptShiftNodes Require Edges.
From ManuscriptShiftSchema Require Schema Models.
From ManuscriptShiftOlder Require Source.
From ManuscriptFullCutObserver Require Schema.
From ManuscriptFullCutSyntax Require Donor.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation raw W R := (model W R(Succ W)).
Local Abbreviation row W R := (fact R(Succ W)).
Local Abbreviation edge := ManuscriptShiftSchema.Schema.edge.

Lemma zero G e t y (model:derives G(raw(e 5)(e 6)))(M:derives G(Models.models e))
 (image:derives G(edge e Zero Zero t y)): derives G(Eq y t).
Proof.
 eapply (ArithmeticSelectedStampPrefixSupply.offset G (Add(e 5)(e 23)) Zero).
 intros J f F mv0 total amount ok.
 pose(P:=ArithmeticTypingOffsetParameters.substitutions F).
 pose(ready:=ArithmeticTypingOffsetModels.substitution_conditions J F ok).
 pose(big:=ArithmeticTypingOffsetOperations.offset_original J F ok).
 pose(aux:=ArithmeticTypingOffsetOperations.offset_model J F ok).
 pose(cap:=ArithmeticTypingOffsetModels.source_input_bound J F ok).
 pose(up:=ArithmeticOffsetSubstitutionCarrier.source_to_offset J P ready).
 pose proof(mv0 _ model)as raw';rewrite model_rename in raw'.
 pose proof(mv0 _ (Models.graph _ _ M))as graph;unfold Edges.graph in graph;rewrite ArithmeticOffsetShiftProgram.model_rename in graph.
 pose proof(mv0 _ image)as im;unfold ManuscriptShiftSchema.Schema.edge in im;
 rewrite ArithmeticOffsetShiftProgram.fact_rename in im.
 cbn [rename_formula]. eapply (ArithmeticOffsetShiftZero.zero_identity J _ Zero _ _
   (ArithmeticOffsetSubstitutionSetup.coherence_conditions _ _ ready)).
 eapply Mixed.copy;[exact raw'|exact graph|exact big|exact aux| | |exact im].
 all:eapply transitive;[|exact up];eapply transitive;[|exact cap];rewrite total;cbn [rename_term];
 first[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
Qed.

Theorem raised G e d D s T k t marks active y n
 (input:derives G(raw(e 1)(e 2)))(out:derives G(raw(e 5)(e 6)))(M:derives G(Models.models e))
 (tree:derives G(row(e 1)(e 2)Tree[e 9;tj d D s T]))(depth:derives G(row(e 1)(e 2)Natural[d;n]))
 (tag:derives G(ManuscriptShiftSchema.Schema.tag e true(e 9)t marks))
 (picked:derives G(edge e Zero k t y))(asked:derives G(Schema.raised e k t active)):
 derives G(Eq active y).
Proof.
 eapply or_elim;[exact asked| |].
 - pose(h:=here G(And(Eq k Zero)(Eq t active))).
   pose(im:=ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)
     (and_left _ _ _ h)(eq_reflexivity _ _)(eq_reflexivity _ _)(under _ _ _ picked)).
   exact(ArithmeticEquality.transitivity _ _ _ _ (ArithmeticEquality.symmetry _ _ _(and_right _ _ _ h))
     (ArithmeticEquality.symmetry _ _ _(zero _ e _ _ (under _ _ _ out)(under _ _ _ M) im))).
 - pose(other:=here G(Schema.offset e k t active)).
   eapply(OriginalPackets.at_model _ (Source.width(e 1)));intros J f R move _ bank.
   rewrite Source.width_ren in bank. pose(mv0:=fun F (h:derives G F)=>move F(under _ _ _ h)).
   pose proof(mv0 _ input)as raw';rewrite model_rename in raw'.
   pose proof(mv0 _ out)as dst;rewrite model_rename in dst.
   pose proof(mv0 _ (Models.original _ _ M))as tg;rewrite TagInductionRules.model_ren in tg.
   pose proof(mv0 _ (Models.graph _ _ M))as graph;unfold Edges.graph in graph;rewrite ArithmeticOffsetShiftProgram.model_rename in graph.
   pose proof(mv0 _ tag)as oldtag;unfold ManuscriptShiftSchema.Schema.tag,SubjectTags.row in oldtag;rewrite fact_rename in oldtag;cbn [map rename_term]in oldtag;rewrite TagPackets.ceiling_ren in oldtag.
   pose proof(mv0 _ tree)as tr;rewrite fact_rename in tr;cbn[map]in tr;rewrite ArithmeticTypedSourceTreeViews.tj_rename in tr.
   pose proof(mv0 _ depth)as dn;rewrite fact_rename in dn.
   pose(sc:=Donor.scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ raw' tg bank(reflexive _ _)tr dn oldtag).
   pose proof(move _ other)as l;unfold Schema.offset in l;rewrite ArithmeticOffsetShiftProgram.fact_rename in l.
   pose proof(mv0 _ picked)as r;unfold ManuscriptShiftSchema.Schema.edge in r;rewrite ArithmeticOffsetShiftProgram.fact_rename in r.
   exact(Mixed.agree J _ _ _ _ _ _ _ _ _ _ _ Zero _ _ _ _ bank dst graph dst graph
     (ArithmeticOrderDeductions.zero _ _) sc l r).
Qed.
Print Assumptions raised.
