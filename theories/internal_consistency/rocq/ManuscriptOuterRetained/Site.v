(** The physical application and its two processed children. The old
    operand fixes the caller's classifier, including at a retained root. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticBinaryConstructors.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptPositiveRouting Require HitTyping RoundBudget Recursion Principal Settings.
From ManuscriptDegreeDescent Require KeptApplication.
From ManuscriptHitSite Require Physical.
From ManuscriptPricedFire Require Frame.
From ManuscriptPassCertificateCost Require Composition.
From ManuscriptOperandWeakening Require Result.
From ManuscriptHitCommon Require Edge.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation ap:=TypingProgram.ap.
Record physical G (e a t:env):Type:= {
 whole:derives G(HitTyping.incoming e(a 0)(a 1)(a 2)(HitTyping.app_cert a)(ap(a 7)(a 8))(ap(t 0)(t 1))(a 14)(a 12));
 old_operator:derives G(HitTyping.incoming e(a 0)(a 1)(a 2)(a 9)(a 7)(t 0)(HitTyping.product a)(a 13));
 old_operand:derives G(HitTyping.incoming e(a 0)(a 1)(a 2)(a 10)(a 8)(t 1)(a 5)(a 11));
 original:TypingViews.premises G(e 11)(Succ(e 10))(TypingProgram.original TypingProgram.elim_app a);
 entire_pass:derives G(HitTyping.pass e(ap(a 7)(a 8))(ap(t 0)(t 1))(t 6)(t 7)(t 10));
 operator_pass:derives G(HitTyping.pass e(a 7)(t 0)(t 2)(t 3)(t 8));
 operand_pass:derives G(HitTyping.pass e(a 8)(t 1)(t 4)(t 5)(t 9));
 kept:derives G(HitTyping.link e(t 2)(t 3)(t 4)(t 5)(t 6)(t 7)Zero)
}.
Arguments whole {_ _ _ _}. Arguments old_operator {_ _ _ _}. Arguments old_operand {_ _ _ _}.
Arguments original {_ _ _ _}. Arguments entire_pass {_ _ _ _}. Arguments operator_pass {_ _ _ _}.
Arguments operand_pass {_ _ _ _}. Arguments kept {_ _ _ _}.

Record input G e a t:Type:= {
 models:derives G(HitTyping.models e);
 funding:derives G(RoundBudget.funding e);
 physical_rows:physical G e a t;
 operator:derives G(Frame.fn e a t);
 operand:derives G(Frame.val e a t);
 path:derives G(Frame.forward e a t);
 operator_price:derives G(Composition.ticket(e 20)(a 9)(t 11));
 operand_price:derives G(Composition.ticket(e 20)(a 10)(t 12));
 edge_price:derives G(Composition.ticket(e 20)(a 10)(t 15))
}.
Arguments models {_ _ _ _}. Arguments funding {_ _ _ _}. Arguments physical_rows {_ _ _ _}.
Arguments operator {_ _ _ _}. Arguments operand {_ _ _ _}. Arguments path {_ _ _ _}.
Arguments operator_price {_ _ _ _}. Arguments operand_price {_ _ _ _}. Arguments edge_price {_ _ _ _}.

Lemma shape G e a t(s:input G e a t):derives G(And(Eq(ap(t 2)(t 4))(t 6))(Eq(ap(t 3)(t 5))(t 7))).
Proof. exact(KeptApplication.outputs _ _ _ _ _ _ _ _ _ _ _ _(Settings.phy_pass _ _(models s))(kept(physical_rows s))). Qed.

Lemma physical_move G J f e a t(m:TypingViews.moves G J f)(s:physical G e a t):
 physical J(act f e)(act f a)(act f t).
Proof.
 destruct s as [head fn arg orig run pf pu link];constructor.
 - pose proof(m _ head)as v;rewrite Recursion.incoming_ren,Principal.cert_ren in v;
   unfold ap in v;rewrite !ArithmeticBinaryConstructors.binary_rename in v;exact v.
 - pose proof(m _ fn)as v;rewrite Recursion.incoming_ren,Principal.product_ren in v;exact v.
 - pose proof(m _ arg)as v;rewrite Recursion.incoming_ren in v;exact v.
 - exact(Principal.orig_ren _ _ _ _ _ m orig).
 - pose proof(m _ run)as v;rewrite Recursion.pass_ren in v;unfold ap in v;
   rewrite !ArithmeticBinaryConstructors.binary_rename in v;exact v.
 - pose proof(m _ pf)as v;rewrite Recursion.pass_ren in v;exact v.
 - pose proof(m _ pu)as v;rewrite Recursion.pass_ren in v;exact v.
 - pose proof(m _ link)as v;rewrite Recursion.link_ren in v;exact v.
Qed.
Lemma move G J f e a t(m:TypingViews.moves G J f)(s:input G e a t):input J(act f e)(act f a)(act f t).
Proof.
 destruct s as [M F site op u path0 op0 u0 edge0];constructor.
 - pose proof(m _ M)as v;rewrite HitTyping.models_ren in v;exact v.
 - pose proof(m _ F)as v;rewrite Physical.funds_ren in v;exact v.
 - exact(physical_move _ _ _ _ _ _ m site).
 - pose proof(m _ op)as v;unfold Frame.fn,HitTyping.pair in v;rewrite Result.pair_ren,Principal.product_ren in v;exact v.
 - pose proof(m _ u)as v;unfold Frame.val,HitTyping.pair in v;rewrite Result.pair_ren in v;exact v.
 - pose proof(m _ path0)as v;unfold Frame.forward,Edge.rows,Edge.code,Edge.tree in v;cbn [rename_formula]in v;
   rewrite !fact_rename in v;exact v.
 - exact(m _ op0).
 - exact(m _ u0).
 - exact(m _ edge0).
Qed.
Print Assumptions shape.
Print Assumptions move.
