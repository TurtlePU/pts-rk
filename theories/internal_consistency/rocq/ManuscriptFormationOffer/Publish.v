(** Recover the decoded rank from the original formation and select its two
    tag wires in the caller's table, preserving the measured proof number. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationOffer Require Measured.
From ManuscriptFormationOperator Require Packet Reserve Carriers.
From ManuscriptFormationGraph Require MeasuredRow.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticElaboration Require SourceGrade Classifier.
From ManuscriptArithmeticDecoration Require TagInduction TagInductionRules RuleStorage Storage TagPackets SubjectTags.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation U:=(unary TSort).
Local Abbreviation raw W R:=(model W R(Succ W)).
Definition models (e:env):=And(raw(e 0)(e 1))(And(SubjectTags.model(Storage.ceiling(e 0))(e 2))(Depth.model(e 3)(e 4))).
Lemma models_ren e f:rename_formula f(models e)=models(act f e).
Proof. unfold models;cbn [rename_formula];rewrite model_rename,TagInductionRules.model_ren,Depth.model_ren;reflexivity. Qed.
Local Ltac carry row move name:=pose proof(move _ row)as name;rewrite fact_rename in name;cbn[map] in name;
  rewrite ?ArithmeticTypedSourceTreeViews.tj_rename,?ArithmeticArgumentPruning.unary_rename in name.
Lemma literal G (e:env) a p h
 (M:derives G(models e))(src:derives G(fact(e 1)(Succ(e 0))Tree[p;tj(e 5)(e 6)(e 7)(U a)]))
 (height:derives G(Depth.tree(e 3)(e 4)p h))(paid:derives G(Le h(e 8)))
 (rank:derives G(SourceGrade.value(e 0)(e 1)a)):derives G(Measured.result e).
Proof.
 pose(tag:=TagInduction.typing _ _ _ _ _ _ _ _ _ (and_left _ _ _ M)(and_left _ _ _(and_right _ _ _ M))src).
 eapply(Classifier.with_value _ _ _ _ _ rank);intros J f move g num;rewrite Measured.moved.
 pose proof(move _ tag) as tk;rewrite TagPackets.packet_ren in tk.
 eapply(TagPackets.open_packet _ _ _ _ _ tk);intros K u next A l ready;rewrite Measured.moved.
 carry src move r1;carry r1 next r2;carry num next numeric.
 pose proof(move _ height)as d;unfold Depth.tree in d;rewrite DepthView.row_ren in d.
 pose proof(next _ d)as h2;rewrite DepthView.row_ren in h2.
 eapply(Measured.put K _ (rn u(rn f a))(rn u(rn f p))A l(rn u g)(rn u(rn f h)));[|exact h2|exact(next _ (move _ paid))].
 destruct ready as [row full marks].
 exact(and_intro _ _ _ r2(and_intro _ _ _ numeric(and_intro _ _ _ row(and_intro _ _ _ full marks)))).
Qed.
Theorem from_measured G (e:env) W R V H a
 (M:derives G(models e))(raw0:derives G(raw W R))(dim:derives G(Depth.model V H))
 (room:derives G(Le(ArithmeticScopeCarrier.scope_limit W)(e 0)))(vx:derives G(Le V(e 3)))
 (packet:derives G(MeasuredRow.pack W R V H(tj(e 5)(e 6)(e 7)(U a))(e 8))):
 derives G(Measured.result e).
Proof.
 eapply(MeasuredRow.take _ _ _ _ _ _ _ _ packet);intros J f p h move row dep paid.
 rewrite Measured.moved. rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in row.
 pose proof(move _ M)as dst;rewrite models_ren in dst.
 pose proof(move _ raw0)as old;rewrite model_rename in old.
 pose proof(move _ room)as fee;cbn[rename_formula]in fee;rewrite ArithmeticScopeCarrier.scope_limit_rename in fee.
 pose proof(move _ dim)as source;rewrite Depth.model_ren in source.
 apply(literal J(act f e)(rn f a)p h dst);
 [eapply ArithmeticScopeCarrier.lift_fact;[exact fee|exact old|exact(and_left _ _ _ dst)|exact row]|
  eapply Carriers.height;[exact source|exact(and_right _ _ _(and_right _ _ _ dst))|exact(move _ vx)|exact dep]|
  exact paid|eapply SourceGrade.from_formation;[exact old|exact(and_left _ _ _ dst)|exact fee|exact row]].
Qed.
Theorem from_inner G (e:env) inner (M:derives G(models e))
 (room:derives G(Le(ArithmeticScopeCarrier.scope_limit inner)(e 0)))(grow:derives G(Le inner(e 3)))
 (original:derives G(Packet.typed inner(e 5)(e 6)(e 7)(e 8))):derives G(Measured.result e).
Proof.
 eapply(Packet.read _ _ _ _ _ _ _ original);intros J f mv0 a fits data;rewrite Measured.moved.
 pose proof(mv0 _ M) as dst;rewrite models_ren in dst.
 pose proof(mv0 _ room)as fee;cbn[rename_formula]in fee;rewrite ArithmeticScopeCarrier.scope_limit_rename in fee.
 eapply(from_measured _ _ (a 0)(a 1)(a 2)(a 3)(a 4)dst(and_left _ _ _ data)(and_left _ _ _(and_right _ _ _ data)));
 [eapply transitive;[apply ArithmeticScopeCarrier.field_limit;exact(fits 0 ltac:(lia))|exact fee]|
 exact(transitive _ _ _ _ (fits 2 ltac:(lia))(mv0 _ grow))|exact(and_right _ _ _(and_right _ _ _ data))].
Qed.
Theorem from_stage G (e:env) z (M:derives G(models e))(w:derives G(Le z(e 0)))(v:derives G(Le z(e 3)))
 (selected:derives G(Reserve.typed z(e 5)(e 6)(e 7)(e 8))):derives G(Measured.result e).
Proof.
 eapply(Reserve.read _ _ _ _ _ _ _ selected);intros J f move inner fee original;rewrite Measured.moved.
 pose proof(move _ M)as dst;rewrite models_ren in dst.
 exact(from_inner _ _ inner dst(transitive _ _ _ _ fee(move _ w))
  (transitive _ _ _ _ (ArithmeticScopeCarrier.carrier_bound _ _ _ fee)(move _ v))original).
Qed.
Print Assumptions from_stage.
