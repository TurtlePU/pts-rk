(** Publish the observed proof at both substituted wires of original rule 11.
    Its old and new classifiers can be arbitrary terms. *)
From ManuscriptMeasuredBetaCut Require Live.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors.
From Stdlib Require Import List.
From ManuscriptFullCutRoot Require Answer.
From ManuscriptFullCutObserver Require Schema Read.
From ManuscriptShiftInduction Require Selected.
From ManuscriptArithmeticDecoration Require TagInduction TagInductionRules TagPackets SubjectTags.
From ManuscriptFormationGraph Require CutCodomain CutState.
From ManuscriptShiftNodes Require Space.
From ManuscriptObservationCost Require Payment.
From ManuscriptLookupFull Require Rows.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Ltac carry_tag m h name:=pose proof(m _ h)as name;unfold ManuscriptFullCutObserver.Schema.tag,SubjectTags.row in name;
 rewrite fact_rename in name;cbn [map rename_term]in name;rewrite TagPackets.ceiling_ren in name.
Local Ltac carry m h name:=pose proof(m _ h)as name;unfold ManuscriptFullCutObserver.Schema.num in name;rewrite fact_rename in name;
 cbn [map]in name.

Lemma before_ren e t B f:rename_term f(Live.before e t B)=Live.before(act f e)(rename_term f t)(rename_term f B).
Proof. unfold Live.before;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma after_ren e x Y f:rename_term f(Live.after e x Y)=Live.after(act f e)(rename_term f x)(rename_term f Y).
Proof. unfold Live.after;rewrite ArithmeticTypedSourceTreeViews.tj_rename;reflexivity. Qed.
Section At.
Context (G:list formula)(e:env)(c y yT t B n full marks b bm cap:term).
Context (inc:le G(e 1)(e 5))(room:le G cap(e 5))
 (raw:derives G(model(e 5)(e 6)(Succ(e 5))))(tagger:derives G(Rows.tags(e 5)(e 22)))
 (family:derives G(row(e 1)(e 2)Tree[c;Live.before e t B]))
 (body:derives G(ManuscriptFullCutObserver.Schema.tag e true c b bm))(arg:derives G(ManuscriptFullCutObserver.Schema.tag e true(e 9)full marks))
 (dn:derives G(ManuscriptFullCutObserver.Schema.num e[e 12;n]))(ds:derives G(ManuscriptFullCutObserver.Schema.num e[e 15;Succ n])).

Lemma chosen p h (stored:derives G(CutState.stored e(Live.after e y yT)p h))(paid:le G h cap)
 (link:derives G(Selected.link ManuscriptFullCutObserver.Schema.K e c(Live.before e t B)p(Live.after e y yT))):
 derives G(Answer.result e(Live.after e y yT)cap full b).
Proof.
 pose(fresh:=and_left _ _ _(and_right _ _ _ stored)).
 pose(packet:=TagInduction.typing _ _ _ _ _ _ _ _ _ raw tagger fresh).
 eapply(TagPackets.open_packet _ _ _ _ _ packet);intros J f m x l tags.
 rewrite Answer.moved,after_ren.
 pose proof(m _ stored)as out;rewrite CutState.stored_ren,after_ren in out.
 pose proof(m _ link)as ln;rewrite Selected.link_ren,before_ren,after_ren in ln.
 pose proof(m _ tagger)as model;unfold Rows.tags in model;rewrite TagInductionRules.model_ren in model.
 pose proof(m _ family)as orig;rewrite fact_rename in orig;cbn [map]in orig;rewrite before_ren in orig. carry_tag m body body'. carry_tag m arg arg'. carry m dn num. carry m ds succ.
 destruct tags as [tr xt lt].
 apply(Answer.put _ _ _ _ _ _ _ _ x l out(m _ paid)(m _ room)model(and_intro _ _ _ tr(and_intro _ _ _ xt lt))).
 pose(ee:=act f e).
 eapply(Read.at_rows J ee (rename_term f c)(rename_term f p)(ee 15)(binary GExtend(ee 13)(ee 14))
   (rename_term f t)(rename_term f B)(ee 12)(ee 13)(rename_term f y)(rename_term f yT) Zero
   (rename_term f full)(rename_term f b)(rename_term f bm)x l(rename_term f marks)(rename_term f full)(rename_term f n) ln(m _ inc)orig
   (and_left _ _ _(and_right _ _ _ out))body' tr arg' num).
 - eapply two_equal;[apply eq_reflexivity| |exact succ].
   apply ArithmeticEquality.successor,ArithmeticEquality.symmetry,arithmetic,addition_zero.
 - apply or_left;apply and_intro;apply eq_reflexivity.
 - exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 arg')(Space.original _ _ _)).

Qed.
End At.

Theorem from_answer G e c y yT t B n full marks b bm cap
 (inc:le G(e 1)(e 5))(room:le G cap(e 5))
 (raw:derives G(model(e 5)(e 6)(Succ(e 5))))(tagger:derives G(Rows.tags(e 5)(e 22)))
 (family:derives G(row(e 1)(e 2)Tree[c;Live.before e t B]))
 (body:derives G(ManuscriptFullCutObserver.Schema.tag e true c b bm))(arg:derives G(ManuscriptFullCutObserver.Schema.tag e true(e 9)full marks))
 (dn:derives G(ManuscriptFullCutObserver.Schema.num e[e 12;n]))(ds:derives G(ManuscriptFullCutObserver.Schema.num e[e 15;Succ n]))
 (replay:derives G(Selected.answer ManuscriptFullCutObserver.Schema.K e c(Live.before e t B)(Live.after e y yT)cap)):
 derives G(Answer.result e(Live.after e y yT)cap full b).
Proof.
 eapply(Selected.read _ _ _ _ _ _ _ _ replay);intros J f p h m stored paid link.
 rewrite Answer.moved,after_ren. rewrite after_ren in stored,link. rewrite before_ren in link.
 pose proof(m _ tagger)as model;unfold Rows.tags in model;rewrite TagInductionRules.model_ren in model.
 pose proof(m _ raw)as dst;rewrite model_rename in dst.
 pose proof(m _ family)as orig;rewrite fact_rename in orig;cbn [map]in orig;rewrite before_ren in orig. carry_tag m body bd. carry_tag m arg ar. carry m dn num. carry m ds succ.
 exact(chosen J(act f e)_ _ _ _ _ _ _ _ _ _ _ (m _ inc)(m _ room)dst model orig bd ar num succ p h stored paid link).
Qed.
Print Assumptions from_answer.
