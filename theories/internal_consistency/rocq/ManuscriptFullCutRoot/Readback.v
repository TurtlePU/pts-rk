(** Query the emitted proof in the prescribed tagger and retain its full
    substitution together with its measured original typing. *)
From Stdlib Require Import List.
From ManuscriptFullCutRoot Require Answer.
From ManuscriptFullCutObserver Require Schema Read.
From ManuscriptShiftInduction Require Selected.
From ManuscriptArithmeticDecoration Require TagInduction TagInductionRules TagPackets SubjectTags.
From ManuscriptFormationGraph Require CutCodomain CutState.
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
 cbn [map]in name;rewrite ?CutCodomain.old_ren in name.

Section At.
Context (G:list formula)(e:env)(c y n full marks b bm cap:term).
Context (inc:le G(e 1)(e 5))(room:le G cap(e 5))
 (raw:derives G(model(e 5)(e 6)(Succ(e 5))))(tagger:derives G(Rows.tags(e 5)(e 22)))
 (family:derives G(row(e 1)(e 2)Tree[c;CutCodomain.old e]))
 (body:derives G(ManuscriptFullCutObserver.Schema.tag e true c b bm))(arg:derives G(ManuscriptFullCutObserver.Schema.tag e true(e 9)full marks))
 (dn:derives G(ManuscriptFullCutObserver.Schema.num e[e 12;n]))(ds:derives G(ManuscriptFullCutObserver.Schema.num e[e 15;Succ n])).

Lemma chosen p h (stored:derives G(CutState.stored e(CutCodomain.dest e y)p h))(paid:le G h cap)
 (link:derives G(Selected.link ManuscriptFullCutObserver.Schema.K e c(CutCodomain.old e)p(CutCodomain.dest e y))):
 derives G(Answer.result e(CutCodomain.dest e y)cap full b).
Proof.
 pose(fresh:=and_left _ _ _(and_right _ _ _ stored)).
 pose(packet:=TagInduction.typing _ _ _ _ _ _ _ _ _ raw tagger fresh).
 eapply(TagPackets.open_packet _ _ _ _ _ packet);intros J f m x l tags.
 rewrite Answer.moved,CutCodomain.dest_ren.
 pose proof(m _ stored)as out;rewrite CutState.stored_ren,CutCodomain.dest_ren in out.
 pose proof(m _ link)as ln;rewrite Selected.link_ren,CutCodomain.old_ren,CutCodomain.dest_ren in ln.
 pose proof(m _ tagger)as model;unfold Rows.tags in model;rewrite TagInductionRules.model_ren in model.
 carry m family orig. carry_tag m body body'. carry_tag m arg arg'. carry m dn num. carry m ds succ.
 destruct tags as [tr xt lt].
 apply(Answer.put _ _ _ _ _ _ _ _ x l out(m _ paid)(m _ room)model(and_intro _ _ _ tr(and_intro _ _ _ xt lt))).
 exact(Read.root J(act f e)_ _ _ _ _ _ _ _ _ _ ln(m _ inc)orig(and_left _ _ _(and_right _ _ _ out))body' tr arg' num succ).
Qed.
End At.

Theorem from_answer G e c y n full marks b bm cap
 (inc:le G(e 1)(e 5))(room:le G cap(e 5))
 (raw:derives G(model(e 5)(e 6)(Succ(e 5))))(tagger:derives G(Rows.tags(e 5)(e 22)))
 (family:derives G(row(e 1)(e 2)Tree[c;CutCodomain.old e]))
 (body:derives G(ManuscriptFullCutObserver.Schema.tag e true c b bm))(arg:derives G(ManuscriptFullCutObserver.Schema.tag e true(e 9)full marks))
 (dn:derives G(ManuscriptFullCutObserver.Schema.num e[e 12;n]))(ds:derives G(ManuscriptFullCutObserver.Schema.num e[e 15;Succ n]))
 (replay:derives G(Selected.answer ManuscriptFullCutObserver.Schema.K e c(CutCodomain.old e)(CutCodomain.dest e y)cap)):
 derives G(Answer.result e(CutCodomain.dest e y)cap full b).
Proof.
 eapply(Selected.read _ _ _ _ _ _ _ _ replay);intros J f p h m stored paid link.
 rewrite Answer.moved,CutCodomain.dest_ren. rewrite CutCodomain.dest_ren in stored,link. rewrite CutCodomain.old_ren in link.
 pose proof(m _ tagger)as model;unfold Rows.tags in model;rewrite TagInductionRules.model_ren in model.
 pose proof(m _ raw)as dst;rewrite model_rename in dst.
 carry m family orig. carry_tag m body bd. carry_tag m arg ar. carry m dn num. carry m ds succ.
 exact(chosen J(act f e)_ _ _ _ _ _ _ _ (m _ inc)(m _ room)dst model orig bd ar num succ p h stored paid link).
Qed.
Print Assumptions from_answer.
