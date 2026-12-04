(** Open the anchored original rule 12. Each recursive comparison uses the
    proof, judgment and position of its own physical child. *)
From Stdlib Require Import List Lia.
From ManuscriptLambdaTransport Require Ports Endpoint.
From ManuscriptSignedBinders Require Transport.
From ManuscriptAnnotatedEquality Require Fold Query Clock.
From ManuscriptSignedAnchor Require Walk Entry.
From ManuscriptAnnotatedHandlers Require Select Visits.
From ManuscriptMeasuredRules Require Generic.
From ManuscriptFinalMidpoint Require Endpoint.
From ManuscriptAnchoredApplication Require Endpoint Visit.
From ManuscriptTaggedProduct Require Principal.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFullCutApplication Require Choices.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptArithmeticDecoration Require TagInductionChildren.
From ManuscriptFinalConv Require Evidence.
From ManuscriptFormationGraph Require RuleGraph CutClause.
From ManuscriptBinderSources Require Fields.
From ManuscriptChangedDomain Require Guards.
From ManuscriptHeightEquality Require Formation Resources.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules ArithmeticBinaryConstructors
 ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticModelCarrier ArithmeticNaturalFunctionality.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation t := Query.trace.
Local Abbreviation rn := rename_term.
Local Abbreviation k := RuleGraph.product_eq.
Local Abbreviation U := (unary TSort).
Local Abbreviation pi := (binary TPi).
Local Abbreviation ext := (binary GExtend).
Local Abbreviation root a p q := (Transport.root true a p q Zero).
Local Abbreviation occ G e d C s x := (Agreement.occurrence G (t e) (e 2) d C s x).
Local Abbreviation num e d n := (fact (t e 1) (Succ (t e 0)) Natural [d;n]).
Local Abbreviation packet e z n X Y := (Evidence.packet (e 5) (e 6) z n X Y).

Definition use := forall G (e a : env) p q n z X Y,
 Transport.inputs G true e a p q Zero ->
 Visit.frame G e (root a p q) (a 0) n z ->
 Visit.frame G e (root a p q) (a 3) (Succ n) z ->
 Visits.leg G e (root a p q) (a 0) (a 1) (a 4) (a 5) (U (a 8)) p ->
 Visits.leg G e (root a p q) (a 3) (ext (a 1) (a 4)) (a 6) (a 7) (U (a 9)) q ->
 occ G e (a 0) (a 1) (pi (a 4) (a 6)) X ->
 occ G e (a 0) (a 1) (pi (a 5) (a 7)) Y ->
 derives G (packet e z n X Y).

Lemma successor G e a n (w : Fold.world G e)
 (guard : derives G (RuleGraph.guard (e 0) (e 1) k a))
 (level : derives G (num e (a 0) n)) : derives G (num e (a 3) (Succ n)).
Proof.
 pose (entry := Agreement.entry _ _ _ (Fold.trace _ _ w)).
 pose (frame := and_left _ _ _ entry).
 pose (raw := Resources.original _ _ (and_left _ _ _ (and_right _ _ _ entry))).
 pose (width := Formation.original_width _ _ _ frame
                 (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ entry)))).
 rewrite (Fold.source_width _ _ w), (Fold.source_table _ _ w) in guard.
 pose (src := Fields.product_source _ _ _ _ guard).
 pose (copy := fun d i => ArithmeticModelCarrier.original_fact G (t e 20) (t e 0)
                   (t e 21) (t e 1) Natural [d;i] width (and_left _ _ _ frame) raw).
 pose (same := ArithmeticNaturalFunctionality.natural_unique G _ _ _ _ _ raw
                  (copy _ _ (Guards.depth _ _ _ _ src)) level).
 exact (two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _) (ArithmeticEquality.successor _ _ _ same)
                  (copy _ _ (Guards.next _ _ _ _ src))).
Qed.

Lemma at_list (consume : use) G e c a cs n z X Y (w : Fold.world G e)
 (hist : derives G (Walk.history e c)) (pos : derives G (Transport.loc e c))
 (shape : derives G (Eq (pair_term (RuleGraph.label k a) (pair_term (RuleGraph.key k a) cs)) c))
 (kids : derives G (fact (e 1) (Succ (e 0)) Children [cs;codes (RuleGraph.kids k a)]))
 (gd : derives G (RuleGraph.guard (e 0) (e 1) k a)) (dn : derives G (num e (a 0) n))
 (cap : derives G (Le c (t e 8))) (digit : derives G (Clock.mark (t e) c z))
 (rw : derives G (Le z (e 3))) (sw : derives G (Le z (e 5)))
 (L : occ G e (a 0) (a 1) (pi (a 4) (a 6)) X)
 (R : occ G e (a 0) (a 1) (pi (a 5) (a 7)) Y) : derives G (packet e z n X Y).
Proof.
 eapply (Ports.open_list k G e c a cs _ w hist pos
           (ManuscriptAnchoredApplication.Endpoint.cap _ _ _ w cap) shape kids).
 intros J f m ps len literal slots; rewrite Evidence.moved.
 change (length ps = 2) in len; destruct ps as [|p [|q [|extra tail]]]; try discriminate len.
 pose (a' := act f a). pose (e' := act f e). pose (key := root a' p q).
 change (derives J (Eq key (rn f c))) in literal.
 pose (w' := Fold.move _ _ _ _ m w).
 pose proof (m _ gd) as gd'; rewrite Generic.guards in gd'.
 pose (cap' := left_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _ literal) (m _ cap)).
 pose proof (m _ pos) as loc; unfold Transport.loc, Entry.position in loc; rewrite PhysicalOccurrence.occurs_ren in loc.
 pose (located := ManuscriptFinalMidpoint.Endpoint.carry _ _ _ _ _ literal loc).
 assert (data : Transport.inputs J true e' a' p q Zero).
 { split; [split; [split; [split |] |] |]; [exact w' |exact gd' |exact cap' |exact located |].
   intros i ix; destruct (slots i ix) as [_ hit tr _]. split; [exact hit |].
   rewrite <-(TagInductionChildren.mapped_nth f (RuleGraph.kids k a) i), CutClause.kids_ren in tr.
   exact tr. }
 destruct (slots 0 ltac:(change (0<2); lia)) as [_ _ domain domain_ih].
 destruct (slots 1 ltac:(change (1<2); lia)) as [_ _ family family_ih].
 change (derives J (fact (e' 1) (Succ (e' 0)) Tree[p;rn f (ej (a 0) (a 1) (a 4) (a 5) (U (a 8)))])) in domain.
 change (derives J (Query.task e' p (rn f (ej (a 0) (a 1) (a 4) (a 5) (U (a 8)))))) in domain_ih.
 change (derives J (fact (e' 1) (Succ (e' 0)) Tree[q;rn f (ej (a 3) (ext (a 1) (a 4)) (a 6) (a 7) (U (a 9)))])) in family.
 change (derives J (Query.task e' q (rn f (ej (a 3) (ext (a 1) (a 4)) (a 6) (a 7) (U (a 9)))))) in family_ih.
 rewrite ArithmeticTypedSourceApplicationRules.ej_rename, ArithmeticArgumentPruning.unary_rename in domain, domain_ih.
 rewrite ArithmeticTypedSourceApplicationRules.ej_rename, ArithmeticBinaryConstructors.binary_rename,
         ArithmeticArgumentPruning.unary_rename in family, family_ih.
 pose (strict := fun i => Principal.strict J key (RuleGraph.label k a') (RuleGraph.key k a') [p;q] i (eq_reflexivity _ key)).
 pose (left_leg := Visits.Leg J e' key (a' 0) (a' 1) (a' 4) (a' 5) (U (a' 8)) p (strict 0) domain domain_ih).
 pose (right_leg := Visits.Leg J e' key (a' 3) (ext (a' 1) (a' 4)) (a' 6) (a' 7) (U (a' 9)) q (strict 1) family family_ih).
 pose proof (m _ dn) as dn'; rewrite fact_rename in dn'.
 pose proof (m _ digit) as mk; rewrite Clock.mark_ren in mk.
 pose (mark := ManuscriptLambdaTransport.Endpoint.mark_at _ _ _ _ _ literal mk).
 pose (gate := Visit.Frame J e' key (a' 0) (rn f n) (rn f z) w' cap' mark (m _ rw) (m _ sw) dn').
 pose (under := Visit.Frame J e' key (a' 3) (Succ (rn f n)) (rn f z) w' cap' mark
                 (m _ rw) (m _ sw) (successor _ _ _ _ w' gd' dn')).
 apply (consume J e' a' p q _ _ _ _ data gate under left_leg right_leg).
 - pose proof (Choices.occurrence_move _ _ _ _ _ _ _ _ _ m L) as o.
   rewrite ArithmeticBinaryConstructors.binary_rename in o; exact o.
 - pose proof (Choices.occurrence_move _ _ _ _ _ _ _ _ _ m R) as o.
   rewrite ArithmeticBinaryConstructors.binary_rename in o; exact o.
Qed.

Theorem rule (consume : use) : Walk.branch RuleGraph.product_eq.
Proof.
 intros G e c a cs w hist pos raw kids gd tests.
 change (derives G (Query.task e c (ej (a 0) (a 1) (pi (a 4) (a 6)) (pi (a 5) (a 7)) (U (a 13))))).
 apply Query.put; intros J f m v fits req.
 rewrite ArithmeticTypedSourceApplicationRules.ej_rename, !ArithmeticBinaryConstructors.binary_rename,
         ArithmeticArgumentPruning.unary_rename in req.
 destruct (Select.from_query _ _ _ _ _ _ _ _ _ req) as [dn cap mark rw sw L R].
 pose proof (m _ raw) as shape; cbn [rename_formula] in shape.
 rewrite !ArithmeticCallSyntax.pair_rename, CutClause.label_ren, CutClause.key_ren in shape.
 pose proof (m _ kids) as children; rewrite fact_rename in children; cbn [map] in children.
 rewrite ArithmeticTypedSourceApplicationRules.codes_rename, CutClause.kids_ren in children.
 pose proof (m _ hist) as prior; rewrite ManuscriptAnchoredApplication.Endpoint.history_ren in prior.
 pose proof (m _ pos) as loc; unfold Entry.position in loc; rewrite PhysicalOccurrence.occurs_ren in loc.
 pose proof (m _ gd) as guard; rewrite Generic.guards in guard.
 exact (at_list consume J (act f e) (rn f c) (act f a) (rn f cs) (v 5) (v 16) (v 6) (v 7)
           (Fold.move _ _ _ _ m w) prior loc shape children guard dn cap mark rw sw L R).
Qed.

Print Assumptions rule.
