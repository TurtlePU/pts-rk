(** The source typing deduction only supplies a paired certificate on the
    selected full and label wires. The original source already gives both
    scopes and their initial degree cap, at a width paid by the trace. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationJoin Require TypedRoot.
From ManuscriptSourceSix Require FormationJoin SignedGraft.
From ManuscriptArithmeticElaboration Require SourceCapInduction SourceCapPacket PassScopeStep.
From ManuscriptHeightEquality Require TraceEntry Resources.
From ManuscriptSourceExit Require RootRows.
From ManuscriptMeasuredBottom Require Canonical.
From ManuscriptUntaggedEquality Require Midpoint.
From ManuscriptSourceCoherence Require UntaggedRows.
From ManuscriptUntaggedErasure Require Window.
From ManuscriptRoundPropagation Require Supply Actions.
From ManuscriptProbeSeed Require SeedAllocation.
From ManuscriptProbeEntry Require ProbeRaw ProbeApplication.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptDegreeDescent Require DegreeCaps.
From ManuscriptArithmeticTyping Require HeadFacts TypingProgram TypingViews.
From ManuscriptArithmeticDecoration Require Storage SubjectTags TagPackets TagInductionRules.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptObservationCost Require Payment.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticTermTowerBounds
 ArithmeticTypedSourceTreeViews ArithmeticAdditionCancellation ArithmeticTreeCodes ArithmeticCallSyntax
 ArithmeticSourceModelWitnesses ArithmeticCheckerFacts ArithmeticOrderDeductions ArithmeticLogicalDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation raw W R := (model W R (Succ W)).
Local Abbreviation empty := HeadFacts.empty.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.

Lemma fee G q : derives G (Le (it 512 q) (Midpoint.fee q)).
Proof.
 change (derives G (Le (it 256 (it 256 q)) (it 256 (it 256 (Window.base q (UntaggedRows.width q)))))).
 do 2 apply ArithmeticTermTowerBounds.monotone. apply ArithmeticAdditionCancellation.extend_right.
Qed.

Lemma funding G a z (entry : derives G (TraceEntry.entry a)) (stage : derives G (RootRows.mark a z)) :
 let q := a 0 in derives G (And (Le (ArithmeticScopeCarrier.scope_limit (Storage.ceiling q)) z)
 (And (Le (Workspace.price (Storage.ceiling q)) z) (Le (Workspace.price q) z))).
Proof.
 pose (q := a 0).
 pose (env := and_left _ _ _ (and_right _ _ _ entry)).
 pose (room := and_right _ _ _ (and_right _ _ _ (Resources.fixed _ a env))).
 pose (bound := transitive _ _ _ _ (fee G q)
   (transitive _ _ _ _ (and_left _ _ _ room)
   (transitive _ _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ room))) (RootRows.paid _ _ _ entry stage)))).
 pose (scope := ArithmeticScopeCarrier.scope_limit (Storage.ceiling (Var 0))).
 pose proof (ArithmeticTermTowerBounds.expression_bound scope G (fun _ => q) q (fun _ => reflexive G q)) as sc.
 unfold scope in sc; rewrite ArithmeticScopeCarrier.scope_limit_subst,TagPackets.ceiling_sub in sc.
 pose proof (ArithmeticTermTowerBounds.expression_bound (Storage.ceiling (Var 0)) G (fun _ => q) q
   (fun _ => reflexive G q)) as ce; rewrite TagPackets.ceiling_sub in ce.
 cbn zeta. apply and_intro; [eapply transitive; [exact sc|eapply transitive; [|exact bound]];
    apply ArithmeticTermTowerBounds.height_monotone; abstract (vm_compute;lia)|].
 apply and_intro; [|eapply transitive; [|exact bound]; apply ArithmeticTermTowerBounds.height_monotone;lia].
 eapply transitive; [|exact bound].
 change (derives G (Le (it 256 (Storage.ceiling q)) (it 256 (it 256 q)))).
 apply ArithmeticTermTowerBounds.monotone. eapply transitive; [exact ce|].
 apply ArithmeticTermTowerBounds.height_monotone; abstract (vm_compute;lia).
Qed.

Definition typed (a t : nat -> term) tags z :=
 And (raw (t 0) (t 1)) (And (TypingProgram.model (t 2) (t 1) (Succ (t 0)) (t 3))
 (And (CertificateLabels.model (t 4) (t 5)) (And (Le (t 0) z) (And (Le (t 2) z) (And (Le (t 4) z)
 (And (TagPackets.ready_formula (a 0) tags (a 8) (t 7) (t 8))
 (CertificateLabels.paired (t 4) (t 5) (t 2) (t 3) Zero empty empty (t 6) (t 7) (t 8)
    ProbeApplication.bottom (Succ Zero)))))))).
Lemma typed_ren a t tags z f : rename_formula f (typed a t tags z) = typed (act f a) (act f t) (rn f tags) (rn f z).
Proof.
 unfold typed; cbn [rename_formula].
 rewrite model_rename,TypingViews.model_ren,SeedAllocation.label_ren,TagPackets.formula_ren,SignedGraft.pair_ren; reflexivity.
Qed.

Definition bank z P B (t : nat -> term) i :=
 nth i [z;P;z;B;t 4;t 5;t 0;t 1;t 2;t 3] Zero.

Theorem at_tables G a tags z t P B (preserve : Actions.preserve_positive) (lower : Actions.lower_peak)
 (entry : derives G (TraceEntry.entry a)) (stage : derives G (RootRows.mark a z))
 (tagger : derives G (SubjectTags.model (Storage.ceiling (a 0)) tags))
 (written : derives G (typed a t tags z))
 (original : derives G (raw z P)) (caps : derives G (DegreeCaps.table z z P B)) : derives G Bot.
Proof.
 pose (r := and_right _ _ _ written). pose (s := and_right _ _ _ r).
 pose (widths := and_right _ _ _ s). pose (r2 := and_right _ _ _ widths).
 pose (r3 := and_right _ _ _ r2). pose (pair := and_right _ _ _ r3).
 pose (b := bank z P B t).
 assert (models : derives G (RootRows.tables b z)).
 { unfold RootRows.tables.
   repeat first [exact original|exact caps|exact (and_left _ _ _ written)|exact (and_left _ _ _ r)|
     exact (and_left _ _ _ s)|exact (and_left _ _ _ widths)|exact (and_left _ _ _ r2)|
     exact (and_left _ _ _ r3)|apply reflexive|apply and_intro]. }
 pose (q := a 0). pose (env := TypedRoot.env a b tags).
 pose (old := Resources.original G a (and_left _ _ _ (and_right _ _ _ entry))).
 pose (point := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ entry)))).
 pose (root := and_right _ _ _ point).
 pose (limit := funding _ _ _ entry stage).
 assert (resources : derives G (SourceCapPacket.resources env)).
 { unfold SourceCapPacket.resources,PassScopeStep.resources.
   repeat first [exact tagger|exact original|exact caps|exact (and_left _ _ _ limit)|
     exact (and_left _ _ _ (and_right _ _ _ limit))|exact (and_right _ _ _ (and_right _ _ _ limit))|
     exact (Payment.within _ _ _ _ _ 0 root)|apply and_intro]. }
 pose (nat0 := and_left _ _ _ (ProbeRaw.construct G (a 0) (a 1) old
   (transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ _ _) (Canonical.width _ _ entry)))).
 pose (packet := SourceCapInduction.from_tree G (a 0) (a 1) tags z P z B (a 8) (nc 0) empty
   (a 9) ArithmeticTypedSourceTreeViews.bottom_type Zero old resources root nat0).
 eapply (TypedRoot.from_payload preserve lower G a b tags z entry stage models).
 exact (FormationJoin.from_packet G env (t 2) (t 3) (t 4) (t 5) Zero empty empty (a 8)
   (t 7) (t 8) (t 6) ProbeApplication.bottom (Succ Zero) tagger packet pair).
Qed.

Theorem exclude G a tags z t (preserve : Actions.preserve_positive) (lower : Actions.lower_peak)
 (entry : derives G (TraceEntry.entry a)) (stage : derives G (RootRows.mark a z))
 (tagger : derives G (SubjectTags.model (Storage.ceiling (a 0)) tags))
 (written : derives G (typed a t tags z)) : derives G Bot.
Proof.
 eapply (Supply.open_one Supply.raw G z Zero Zero); intros J f m P _ raw0.
 eapply (Supply.open_one Supply.caps J (rn f z) (rn f z) P); intros I g u B _ caps.
 pose (v := Supply.join _ _ _ _ _ m u). pose (k := fun i => g (f i)).
 pose proof (v _ entry) as source; rewrite TraceEntry.entry_ren in source.
 pose proof (v _ stage) as paid; rewrite RootRows.mark_ren in paid.
 pose proof (v _ tagger) as tag_model; rewrite TagInductionRules.model_ren in tag_model.
 pose proof (v _ written) as typed0; rewrite typed_ren in typed0.
 change (derives J (raw (rn f z) P)) in raw0. pose proof (u _ raw0) as raw1.
 rewrite model_rename in raw1.
 change (derives I (raw (rn g (rn f z)) (rn g P))) in raw1.
 rewrite ArithmeticEquality.rename_term_comp in raw1.
 change (derives I (DegreeCaps.table (rn g (rn f z)) (rn g (rn f z)) (rn g P) B)) in caps.
 rewrite ArithmeticEquality.rename_term_comp in caps.
 exact (at_tables I (act k a) (rn k tags) (rn k z) (act k t) (rn g P) B preserve lower source paid tag_model typed0 raw1 caps).
Qed.
Print Assumptions funding.
Print Assumptions at_tables.
Print Assumptions exclude.
