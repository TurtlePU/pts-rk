(** Induction data at a firing application.  The two processed children
    retain the caller's classifier and grade; the signed operand row
    points from its old subject to its processed subject. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticBinaryConstructors.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPositiveRouting Require HitTyping Principal Settings RoundBudget.
From ManuscriptHitSite Require Physical Site.
From ManuscriptPassCertificateCost Require Composition Double.
From ManuscriptHitPricedStart Require Endpoint.
From ManuscriptHitCommon Require Edge.
From ManuscriptPricedReturn Require AtApplication Heights.
From ManuscriptOperandWeakening Require Result.
From ManuscriptReachSetup Require Models.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped(rn f)).
Definition wires oh ov F L U N x y cf cu count op arg o w eu : env :=
 fields[oh;ov;F;L;U;N;x;y;cf;cu;count;op;arg;o;w;eu](fun _=>Zero).
Definition fn (e a t:env):=HitTyping.pair e(a 0)(a 1)(a 2)(t 11)(t 2)(t 3)(HitTyping.product a)(a 13).
Definition val (e a t:env):=HitTyping.pair e(a 0)(a 1)(a 2)(t 12)(t 4)(t 5)(a 5)(a 11).
Definition forward (e a t:env):=Edge.rows(e 6)(e 7)(a 0)(a 8)(t 4)(t 13)(t 14)(t 15).
Definition hit G (e a t:env):=HitTyping.site G e a(t 0)(t 1)(t 2)(t 3)(t 4)(t 5)(t 6)(t 7)(t 8)(t 9)(t 10).
Record input G e a t:Type:={
 models:derives G(HitTyping.models e);
 funding:derives G(RoundBudget.funding e);
 fired:hit G e a t;
 operator:derives G(fn e a t);
 operand:derives G(val e a t);
 path:derives G(forward e a t);
 operator_price:derives G(Composition.ticket(e 20)(a 9)(t 11));
 operand_price:derives G(Composition.ticket(e 20)(a 10)(t 12));
 edge_price:derives G(Composition.ticket(e 20)(a 10)(t 15))
}.
Arguments models {_ _ _ _}. Arguments funding {_ _ _ _}. Arguments fired {_ _ _ _}.
Arguments operator {_ _ _ _}. Arguments operand {_ _ _ _}. Arguments path {_ _ _ _}.
Arguments operator_price {_ _ _ _}. Arguments operand_price {_ _ _ _}. Arguments edge_price {_ _ _ _}.

Lemma move G J f e a t (mv:TypingViews.moves G J f)(s:input G e a t):input J(act f e)(act f a)(act f t).
Proof.
 destruct s as [M F site op u path0 op0 u0 edge0];constructor.
 - pose proof(mv _ M)as v;rewrite HitTyping.models_ren in v;exact v.
 - pose proof(mv _ F)as v;rewrite Physical.funds_ren in v;exact v.
 - eapply Physical.move; [exact mv|exact site].
 - pose proof(mv _ op)as v;unfold fn,HitTyping.pair in v;rewrite Result.pair_ren,Principal.product_ren in v;exact v.
 - pose proof(mv _ u)as v;unfold val,HitTyping.pair in v;rewrite Result.pair_ren in v;exact v.
 - pose proof(mv _ path0)as v;unfold forward,Edge.rows,Edge.code,Edge.tree in v;cbn [rename_formula]in v;
   rewrite !fact_rename in v;exact v.
 - exact(mv _ op0).
 - exact(mv _ u0).
 - exact(mv _ edge0).
Qed.
Definition bank(e:env):=fields[e 2;e 3;e 6;e 7;e 8;e 9](fun _=>Zero).
Lemma at_bank G (e:env) n D E c s h T g (M:derives G(HitTyping.models e))
 (typed:derives G(HitTyping.pair e n D E c s h T g)):derives G(Site.child(bank e)n D E c s h T g).
Proof. exact(and_intro _ _ _ (Settings.raw _ _ M)(and_intro _ _ _ (Settings.dest_typing _ _ M)
  (and_intro _ _ _ (Settings.dest_labels _ _ M)typed))). Qed.
Definition caps (e a t:env):=Endpoint.caps (Double.ceiling(AtApplication.pool e a))
  (Endpoint.data a(t 2)(t 4)(t 11)(t 12)Zero(t 15)).
Theorem prices G e a t (s:input G e a t):derives G(caps e a t).
Proof.
 pose(m:=models s).
 exact(and_right _ _ _(Endpoint.from_hit G e a (bank e)(bank e)(t 0)(t 1)(t 2)(t 3)(t 4)(t 5)
    (t 6)(t 7)(t 8)(t 9)(t 10)(t 11)(t 12)Zero(t 15)m(funding s)(fired s)
    (at_bank _ _ _ _ _ _ _ _ _ _ m(operator s))(at_bank _ _ _ _ _ _ _ _ _ _ m(operand s))
    (operator_price s)(operand_price s)(zero _ _)(edge_price s))).
Qed.
Print Assumptions prices.
