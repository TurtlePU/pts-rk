(** Transfer the old key, height and both tag wires to the next joint receiver. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticTermTowerBounds ArithmeticParallelPassBudget ArithmeticRelativeModelCarrier ArithmeticModelCarrier
 ArithmeticPositiveMonotonicity ArithmeticSuccessorDeductions ArithmeticDomainSyntax ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning.
From ManuscriptLookupFull Require Rows Extension Invariant Mark.
From ManuscriptLookupPrice Require Schedule.
From ManuscriptArithmeticPass Require Workspace.

From ManuscriptFormationOperator Require Carriers Staged.
From ManuscriptArithmeticDecoration Require TagPackets TagInductionRules SubjectTags Storage RuleStorage.
From ManuscriptArithmeticElaboration Require Allocation.
From ManuscriptFormationHeight Require Depth.
From ManuscriptFormationGraph Require MeasuredRow.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation U:=(unary TSort).
Lemma ready G W q K A p d m (wk:le G W q)(old:derives G(Rows.tags W K))(new:derives G(Rows.tags q A))
 (src:derives G(TagPackets.ready_formula W K p d m)):derives G(TagPackets.ready_formula q A p d m).
Proof.
 pose(grow:=ArithmeticParallelPassBudget.expression_monotone (Storage.ceiling(Var 0)) G(fun _=>W)(fun _=>q)(fun _=>wk)).
 pose(row:=and_left _ _ _ src);apply and_intro;[|exact(and_right _ _ _ src)].
 apply and_intro;[eapply transitive;[exact(and_left _ _ _ row)|exact(ArithmeticSuccessorDeductions.successor_monotone _ _ _ grow)]|].
 eapply ArithmeticPositiveMonotonicity.use_included;[|exact(and_left _ _ _ row)|exact(and_right _ _ _ row)].
 eapply(ArithmeticRelativeModelCarrier.included_models _ SubjectTags.program (Storage.ceiling W)(Storage.ceiling q) Zero Zero Zero Zero K A);
 [exact grow|apply reflexive|unfold ArithmeticPositiveMonotonicity.included;apply all_intro,imp_intro,imp_intro,imp_intro,here|exact old|exact new].
Qed.
Theorem same G W S V H q R L A j cap p h K d m
 (old:derives G(model W S(Succ W)))(od:derives G(Depth.model V H))(dst:derives G(model q R(Succ q)))
 (hd:derives G(Depth.model(Schedule.depth q)L))(tags:derives G(Rows.tags q A))(wq:le G W q)(vq:le G V q)
 (row:derives G(Rows.rows W S V H j cap p h K d m)):
 derives G(Rows.rows q R(Schedule.depth q)L j cap p h A d m).
Proof.
 pose(s:=and_left _ _ _ row);pose(tag:=and_right _ _ _ row).
 apply and_intro.
 - apply and_intro;[exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ wq old dst(and_left _ _ _ s))|].
   apply and_intro;[exact(Carriers.height _ _ _ _ _ _ _ od hd(Schedule.old_depth_room _ _ _ vq)(and_left _ _ _(and_right _ _ _ s)))|exact(and_right _ _ _(and_right _ _ _ s))].
 - exact(and_intro _ _ _ tags(ready _ _ _ _ _ _ _ _ wq(and_left _ _ _ tag)tags(and_right _ _ _ tag))).
Qed.
Definition fixed q R L A j cap p h d m:=Rows.rows q R(Schedule.depth q)L j cap p h A d m.
Theorem at_receiver G q R L A n D t g cap Z (dst:derives G(model q R(Succ q)))
 (ht:derives G(Depth.model(Schedule.depth q)L))(tagger:derives G(Rows.tags q A))
 (old:derives G(Invariant.packet q n D t g cap))
 (use:forall J f,mv G J f->forall p h d m,
   derives J(fixed(rn f q)(rn f R)(rn f L)(rn f A)(rn f(tj n D t(U g)))(rn f cap)p h d m)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Invariant.read _ _ _ _ _ _ _ _ old);intros J f mf W V wq vq frame.
 pose(out:=and_right _ _ _(and_right _ _ _ frame)).
 eapply(RoundLogic.eliminate _ 2 _ _ _ _ _ out);intros I u mu a fits data;cbn [map]in data;rewrite Extension.literal in data.
 pose(raw:=and_left _ _ _ data);pose(dim:=and_left _ _ _(and_right _ _ _ data)).
 eapply(Rows.read _ _ _ _ _ _ _ _ (and_right _ _ _(and_right _ _ _ data)));intros N v mv0 b costs selected.
 pose(fu:=Allocation.compose _ _ _ _ _ mf mu);pose(all:=Allocation.compose _ _ _ _ _ fu mv0).
 pose proof(all _ dst)as src;rewrite model_rename in src.
 pose proof(all _ ht)as height;rewrite Depth.model_ren in height;unfold Schedule.depth,Workspace.price in height;rewrite ArithmeticTermTowerBounds.iterate_rename in height.
 pose proof(all _ tagger)as tags;unfold Rows.tags in tags;rewrite TagInductionRules.model_ren in tags.
 pose proof(mv0 _ raw)as old_raw;rewrite model_rename in old_raw.
 pose proof(mv0 _ dim)as old_dim;rewrite Depth.model_ren in old_dim.
 pose proof(mu _ wq)as aw;pose proof(mv0 _ aw)as bw;cbn [rename_formula]in bw;rewrite !ArithmeticEquality.rename_term_comp in bw.
 pose proof(mu _ vq)as av;pose proof(mv0 _ av)as bv;cbn [rename_formula]in bv;rewrite !ArithmeticEquality.rename_term_comp in bv.
 rewrite !ArithmeticDomainSyntax.rename_formula_comp;apply(use N _ all(b 0)(b 1)(b 3)(b 4)).
 unfold fixed;rewrite !ArithmeticTypedSourceTreeViews.tj_rename,!ArithmeticArgumentPruning.unary_rename.
 rewrite !ArithmeticTypedSourceTreeViews.tj_rename,!ArithmeticArgumentPruning.unary_rename in selected.
 cbn [rename_term] in old_raw.
 rewrite !ArithmeticEquality.rename_term_comp in selected;rewrite !ArithmeticEquality.rename_term_comp in old_raw;rewrite !ArithmeticEquality.rename_term_comp in old_dim.
 eapply same;[exact old_raw|exact old_dim|exact src|exact height|exact tags|exact bw|exact bv|exact selected].
Qed.
Print Assumptions same.
Print Assumptions at_receiver.
