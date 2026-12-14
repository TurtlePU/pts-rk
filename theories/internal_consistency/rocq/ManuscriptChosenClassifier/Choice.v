(** Compare formations chosen independently by source rules. Their certified
    heights determine the comparison digit in the original trace. *)
From Stdlib Require Import List Lia.
From ManuscriptHeightEquality Require TraceEntry Resources.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptSourceWrites Require FormationWrite.
From ManuscriptComparisonCases Require FormationAgreement PairLevel.
From ManuscriptGeneratedComparison Require Conversion.
From ManuscriptPassSize Require PhaseDigit.
From ManuscriptSourceSix Require SignedGraft.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticAdditionOrder
 ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticFactTransport.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation pair := CertificateLabels.paired.

Lemma formed_ren Q R tags d C T a p A l g f :
 rename_formula f (Faithful.formed Q R tags d C T a p A l g) =
 Faithful.formed (rn f Q) (rn f R) (rn f tags) (rn f d) (rn f C) (rn f T)
  (rn f a) (rn f p) (rn f A) (rn f l) (rn f g).
Proof.
 unfold Faithful.formed; cbn [rename_formula]; rewrite !fact_rename,TagPackets.formula_ren.
 cbn [map]; rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename; reflexivity.
Qed.

Theorem agreement G e tags h k d C T a b p q A l B j g u n
 (entry : derives G (TraceEntry.entry e)) (space : derives G (TraceEntry.comparison_room e))
 (tagger : derives G (SubjectTags.model (Storage.ceiling (e 0)) tags))
 (bounded_left : derives G (Le h (e 8))) (bounded_right : derives G (Le k (e 8)))
 (left : derives G (Depth.tree (e 18) (e 19) p h)) (right : derives G (Depth.tree (e 18) (e 19) q k))
 (depth : derives G (fact (e 1) (Succ (e 0)) Natural [d;n]))
 (first : derives G (Faithful.formed (e 0) (e 1) tags d C T a p A l g))
 (second : derives G (Faithful.formed (e 0) (e 1) tags d C T b q B j u))
 : derives G (And (Eq A B) (And (Eq a b) (Eq g u))).
Proof.
 pose (env := and_left _ _ _ (and_right _ _ _ entry)).
 assert (md : derives G (PairLevel.resources e tags)) by exact (and_intro _ _ _ env (and_intro _ _ _ tagger space)).
 pose (frame := and_left _ _ _ entry).
 pose proof (PhaseDigit.comparison_fits _ _ _ _ _ _ _ _ _ _ _ _ _ (Add h k) frame
   (ArithmeticAdditionOrder.monotone _ _ _ _ _ bounded_left bounded_right)) as span.
 eapply (ArithmeticSourceModelWitnesses.with_digit _ _ _ _ _ (Conversion.index e (Add h k)) _
   (Resources.tower _ _ env) span); intros I f z m paid pos.
 pose proof (m _ md) as next; rewrite PairLevel.resources_ren in next.
 change (derives G (Le (Conversion.index e (Add h k)) (e 11))) in span.
 pose proof (m _ span) as room; cbn [rename_formula] in room; rewrite Conversion.index_ren in room.
 rewrite Conversion.index_ren in pos.
 pose proof (m _ left) as hl; unfold Depth.tree in hl; rewrite DepthView.row_ren in hl.
 pose proof (m _ right) as hr; unfold Depth.tree in hr; rewrite DepthView.row_ren in hr.
 pose proof (m _ first) as f1; rewrite formed_ren in f1.
 pose proof (m _ second) as f2; rewrite formed_ren in f2.
 pose proof (m _ depth) as dep; rewrite fact_rename in dep.
 pose (l1 := and_right _ _ _ f1). pose (l2 := and_right _ _ _ f2).
 exact (FormationAgreement.from_formations I (act f e) (rn f tags) (rn f h) (rn f k) z (rn f p) (rn f q)
   (rn f d) (rn f C) (rn f T) (rn f a) (rn f b) (rn f n) (rn f A) (rn f l) (rn f B) (rn f j) (rn f g) (rn f u)
   next room paid pos hl hr (and_left _ _ _ f1) (and_left _ _ _ f2) dep
   (and_left _ _ _ (and_right _ _ _ l1)) (and_left _ _ _ (and_right _ _ _ l2))
   (and_left _ _ _ l1) (and_left _ _ _ l2)).
Qed.

Theorem retarget G e tags h k d C T a b p q A l B j g u n L K V H D E c s labels
 (entry : derives G (TraceEntry.entry e)) (space : derives G (TraceEntry.comparison_room e))
 (tagger : derives G (SubjectTags.model (Storage.ceiling (e 0)) tags))
 (bounded_left : derives G (Le h (e 8))) (bounded_right : derives G (Le k (e 8)))
 (left : derives G (Depth.tree (e 18) (e 19) p h)) (right : derives G (Depth.tree (e 18) (e 19) q k))
 (depth : derives G (fact (e 1) (Succ (e 0)) Natural [d;n]))
 (first : derives G (Faithful.formed (e 0) (e 1) tags d C T a p A l g))
 (second : derives G (Faithful.formed (e 0) (e 1) tags d C T b q B j u))
 (written : derives G (pair L K V H n D E c s labels A g)) : derives G (pair L K V H n D E c s labels B u).
Proof.
 pose (same := agreement G e tags h k d C T a b p q A l B j g u n entry space tagger
   bounded_left bounded_right left right depth first second).
 exact (FormationWrite.at_equal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ same)
   (and_right _ _ _ (and_right _ _ _ same)) written).
Qed.

(** A telescope lookup needs one measured representative. Any other measured
    formation of the same original type gives the same two lookup rows. *)
Lemma lookup G W P V K D E i A B g u (same : derives G (And (Eq A B) (Eq g u)))
 (index : derives G (Faithful.output W P V K D E i A g)) : derives G (Faithful.output W P V K D E i B u).
Proof.
 apply and_intro.
 - eapply (ArithmeticFactTransport.transport G P (Succ W) Lookup [D;i;A] [D;i;B]);
   [repeat split; first [exact (and_left _ _ _ same)|apply eq_reflexivity|exact tt]|exact (and_left _ _ _ index)].
 - eapply (ArithmeticFactTransport.transport G K (Succ V) Maximum [E;i;g] [E;i;u]);
   [repeat split; first [exact (and_right _ _ _ same)|apply eq_reflexivity|exact tt]|exact (and_right _ _ _ index)].
Qed.
Print Assumptions agreement.
Print Assumptions retarget.
Print Assumptions lookup.
