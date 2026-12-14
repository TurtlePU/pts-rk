(** Lift both signed children of a product through its actual shifts and
    assemble the Church tuple in fixed receiving tables. *)
From Stdlib Require Import List.
From ManuscriptUntaggedEquality Require Import Congruence Sites.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptSourceSix Require SignedApplication ChurchCongruence Receiver.
From ManuscriptSignedShift Require Allocated Schedule Endpoint.
From PTSrk.SelfConsistency Require Import ArithmeticScopeViews ArithmeticBinaryConstructors ArithmeticModelCarrier ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation ap:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation dummy:=TypingProgram.dummy.
Local Abbreviation pr:=(ChurchCongruence.prefix(nc 3)(nc 3)).
Local Abbreviation sc R W n t:=(fact R(Succ W)Scope[n;t]).
Local Abbreviation shift R W s u:=(fact R(Succ W)Shift[Zero;s;u]).
Local Abbreviation six V R W H:=(TypingProgram.model V R(Succ W)H).
Lemma shifted G S H W R z U P T K n x y u v b
 (old:derives G(six S R W H))(raw:derives G(model W R(Succ W)))(dst:derives G(model U P(Succ U)))(new:derives G(six T P U K))
 (s:derives G(Le S z))(w:derives G(Le W z))(r:derives G(Le(Schedule.receiver z)U))(t:derives G(Le(Schedule.receiver z)T))
 (sx:derives G(shift R W x u))(sy:derives G(shift R W y v))(body:derives G(answer S H b n x y)):
 derives G(answer T K T(Succ n)u v).
Proof.
 eapply Sites.take;[exact body|];intros J f d m _ row;rewrite answer_ren.
 pose proof(m _ old)as O;pose proof(m _ new)as N;rewrite TypingViews.model_ren in O,N.
 pose proof(m _ raw)as M;pose proof(m _ dst)as C;rewrite model_rename in M,C.
 pose proof(m _ sx)as l;pose proof(m _ sy)as h;rewrite fact_rename in l,h.
 pose proof(m _ r)as a;pose proof(m _ t)as b';cbn[rename_formula]in a,b';unfold Schedule.receiver,Schedule.shifts,Schedule.middle in a,b';
 rewrite !ArithmeticTermTowerBounds.iterate_rename in a,b'.
 pose(D:=Allocated.at_receiver J _ _ _ _ (rn f z) _ _ _ _ true (rn f n)d (rn f x)(rn f y)Zero(rn f u)(rn f v)
   (m _ s)(m _ w)a b' M O C N(zero _ _)row l h).
 eapply(Sites.take J _ _ _ (Succ(rn f n)) _ _ _ D);intros I g p inc _ out;rewrite answer_ren.
 eapply Sites.put;[exact(Payment.within _ _ _ _ _ 1 out)|exact out].
Qed.
Definition church x y:=TypingProgram.pi_code(nc 3)(nc 3)x y.
Definition scopes G W R n x u:=
 (derives G(sc R W n dummy)*derives G(sc R W(Succ n)pr)*
  derives G(sc R W(Succ n)(ap pr x))*derives G(sc R W(Succ n)u))%type.
Lemma visible G W R n x u (raw:derives G(model W R(Succ W)))(whole:derives G(sc R W n(church x u))):scopes G W R n x u.
Proof.
 pose(shell:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode _ _ n dummy (ap(ap pr x)u)raw whole).
 pose(body:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode _ _(Succ n)(ap pr x)u raw(and_right _ _ _ shell)).
 pose(op:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode _ _(Succ n)pr x raw(and_left _ _ _ body)).
 exact(and_left _ _ _ shell,and_left _ _ _ op,and_left _ _ _ body,and_right _ _ _ body).
Qed.
(** Source, abstraction, shifting and final congruence receivers. The
    underlying original checker changes once, when crossing the shifts. *)
Record supply G (p:nat->term):Type:={
 raw_model:derives G(model(p 2)(p 3)(Succ(p 2)));
 receiving_raw:derives G(model(p 7)(p 8)(Succ(p 7)));
 old_model:derives G(six(p 0)(p 3)(p 2)(p 1));
 abstraction_model:derives G(six(p 4)(p 3)(p 2)(p 5));
 shift_model:derives G(six(p 9)(p 8)(p 7)(p 10));
 prefix_model:derives G(six(p 11)(p 8)(p 7)(p 12));
 body_model:derives G(six(p 13)(p 8)(p 7)(p 14));
 result_model:derives G(six(p 15)(p 8)(p 7)(p 16));
 include_old:derives G(Le(p 0)(p 4));
 abstract_raw:derives G(Le(SignedApplication.base(p 0)dummy)(p 2));
 abstract_space:derives G(Le(lambda_room(p 0))(p 4));
 cover_abstract:derives G(Le(p 4)(p 6));
 cover_raw:derives G(Le(p 2)(p 6));
 shift_raw:derives G(Le(Schedule.receiver(p 6))(p 7));
 shift_space:derives G(Le(Schedule.receiver(p 6))(p 9));
 include_raw:derives G(Le(p 2)(p 7));
 prefix_raw:derives G(Le(SignedApplication.base(p 9)pr)(p 7));
 prefix_space:derives G(Le(ChurchCongruence.shell(p 9)pr)(p 11));
 body_raw:derives G(Le(Receiver.raw_width(p 11))(p 7));
 body_space:derives G(Le(Receiver.width(p 11))(p 13));
 result_raw:derives G(Le(SignedApplication.base(p 13)dummy)(p 7));
 result_space:derives G(Le(lambda_room(p 13))(p 15))
}.
Lemma move_supply G J f p (m:mv G J f)(F:supply G p):supply J(act f p).
Proof.
 constructor.
 - pose proof(m _ (raw_model G p F))as h; rewrite model_rename in h;exact h.
 - pose proof(m _ (receiving_raw G p F))as h; rewrite model_rename in h;exact h.
 - pose proof(m _ (old_model G p F))as h; rewrite TypingViews.model_ren in h;exact h.
 - pose proof(m _ (abstraction_model G p F))as h; rewrite TypingViews.model_ren in h;exact h.
 - pose proof(m _ (shift_model G p F))as h; rewrite TypingViews.model_ren in h;exact h.
 - pose proof(m _ (prefix_model G p F))as h; rewrite TypingViews.model_ren in h;exact h.
 - pose proof(m _ (body_model G p F))as h; rewrite TypingViews.model_ren in h;exact h.
 - pose proof(m _ (result_model G p F))as h; rewrite TypingViews.model_ren in h;exact h.
 - pose proof(m _ (include_old G p F))as h; exact h.
 - pose proof(m _ (abstract_raw G p F))as h; cbn[rename_formula]in h;rewrite ChurchCongruence.base_ren in h;exact h.
 - pose proof(m _ (abstract_space G p F))as h; cbn[rename_formula]in h;rewrite lambda_room_ren in h;exact h.
 - pose proof(m _ (cover_abstract G p F))as h; exact h.
 - pose proof(m _ (cover_raw G p F))as h; exact h.
 - pose proof(m _ (shift_raw G p F))as h; cbn[rename_formula]in h;unfold Schedule.receiver,Schedule.shifts,Schedule.middle in h;rewrite !ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - pose proof(m _ (shift_space G p F))as h; cbn[rename_formula]in h;unfold Schedule.receiver,Schedule.shifts,Schedule.middle in h;rewrite !ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - pose proof(m _ (include_raw G p F))as h; exact h.
 - pose proof(m _ (prefix_raw G p F))as h; cbn[rename_formula]in h;rewrite ChurchCongruence.base_ren in h;exact h.
 - pose proof(m _ (prefix_space G p F))as h; cbn[rename_formula]in h;rewrite ChurchCongruence.shell_ren in h;exact h.
 - pose proof(m _ (body_raw G p F))as h; cbn[rename_formula]in h;unfold Receiver.raw_width in h;rewrite ChurchCongruence.base_ren in h;exact h.
 - pose proof(m _ (body_space G p F))as h; cbn[rename_formula]in h;rewrite Receiver.width_ren in h;exact h.
 - pose proof(m _ (result_raw G p F))as h; cbn[rename_formula]in h;rewrite ChurchCongruence.base_ren in h;exact h.
 - pose proof(m _ (result_space G p F))as h; cbn[rename_formula]in h;rewrite lambda_room_ren in h;exact h.
Qed.
Theorem build G p n a b a' b' x y x' y' c d (F:supply G p)
 (op:derives G(answer(p 0)(p 1)c n a a'))(arg:derives G(answer(p 0)(p 1)d(Succ n)b b'))
 (sx:derives G(shift(p 3)(p 2)a x))(sx':derives G(shift(p 3)(p 2)a' x'))
 (sy:derives G(shift(p 3)(p 2)(lam dummy b)y))(sy':derives G(shift(p 3)(p 2)(lam dummy b')y'))
 (sl:derives G(sc(p 3)(p 2)n(church x y)))(sr:derives G(sc(p 3)(p 2)n(church x' y'))):
 derives G(answer(p 15)(p 16)(lambda_bound(p 13))n(church x y)(church x' y')).
Proof.
 destruct F as [raw_model receiving_raw old_model abstraction_model shift_model prefix_model body_model result_model include_old abstract_raw abstract_space cover_abstract cover_raw shift_raw shift_space include_raw prefix_raw prefix_space body_raw body_space result_raw result_space].
 pose proof(visible _ _ _ _ _ _ raw_model sl)as [[[annot pref] _] first].
 pose proof(visible _ _ _ _ _ _ raw_model sr)as [[[_ _] second] _].
 assert(ab:derives G(answer(p 4)(p 5)(lambda_bound(p 0))n(lam dummy b)(lam dummy b'))).
 { exact(under_lambda G _ _ _ _ _ _ n d b b' old_model abstraction_model raw_model abstract_raw abstract_space annot arg). }
 assert(domain:derives G(answer(p 9)(p 10)(p 9)(Succ n)x x')).
 { exact(shifted G (p 0)(p 1)(p 2)(p 3)(p 6)(p 7)(p 8)(p 9)(p 10) n a a' x x' c
  old_model raw_model receiving_raw shift_model (transitive _ _ _ _ include_old cover_abstract) cover_raw shift_raw shift_space sx sx' op). }
 assert(codomain:derives G(answer(p 9)(p 10)(p 9)(Succ n)y y')).
 { exact(shifted G (p 4)(p 5)(p 2)(p 3)(p 6)(p 7)(p 8)(p 9)(p 10) n(lam dummy b)(lam dummy b')y y' (lambda_bound(p 0))
  abstraction_model raw_model receiving_raw shift_model cover_abstract cover_raw shift_raw shift_space sy sy' ab). }
 eapply(ChurchCongruence.product_fields _ (p 9)(p 10)(p 11)(p 12)(p 13)(p 14)(p 15)(p 16)(p 7)(p 8)
 n(nc 3)(nc 3)x x' y y'(p 9)(p 9));first[assumption|eapply ArithmeticModelCarrier.original_fact;[exact include_raw|exact raw_model|exact receiving_raw|assumption]].
Qed.
Print Assumptions shifted.
Print Assumptions build.
