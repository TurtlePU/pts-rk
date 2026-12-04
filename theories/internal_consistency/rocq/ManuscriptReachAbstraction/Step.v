(** The local obligation is established only at an actual parent request.
    Its body continuation is called on the proof key returned by weakening. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFormulaActions ArithmeticPairSquaring.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptDeletionWalk Require Import Invariant Services Rules Abstraction Binder AbstractionView LambdaRule.
From ManuscriptDeletionWalk Require Walk.
From ManuscriptCompactBinder Require Branch Lambda.
From ManuscriptDeletionReach Require Driver Request.
From ManuscriptReachAbstraction Require Body.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).

Definition covered R G p a w t := forall J f, moves G J f -> forall q,
 derives J(Le q (ArithmeticPairSquaring.square(rn f(w 9)))) ->
 derives J(Request.test R(act f p)(body_row(act f a))
   (Abstraction.state(act f a)(act f w)(witness(act f t)q))).

Definition access R C := forall G p a w t Z,
 derives G(subst_formula p C) ->
 derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)) ->
 packet G p a w -> derives G(Request.test R p(coords intro_lam a)w) ->
 derives G(shapes a w t) -> derives G(wires p a w t) -> derives G(shifts p a w t) ->
 (forall J f, moves G J f -> forall d, Branch.local J(act f p)(act f a)(act f w)(act f t)d ->
   covered R J(act f p)(act f a)(act f w)(classified(act f t)(d 5)) ->
   derives J(rename_formula f Z)) -> derives G Z.

Lemma move_guard G J f R p a w (m:moves G J f)
 (reach:derives G(Request.test R p(coords intro_lam a)w)):
 derives J(Request.test R(act f p)(coords intro_lam(act f a))(act f w)).
Proof.
 pose proof(m _ reach)as H; rewrite Request.test_ren in H.
 eapply(eq_rect _ (derives J) H _);apply Request.test_ext;intros;
   first[reflexivity|apply Abstraction.head_ren;cbn;auto 8].
Qed.

Theorem deduct R C (stable:Body.stable R)(supply:access R C) :
 Driver.branch R(Walk.setup C)intro_lam.
Proof.
 intros G p a w funding model head registers children original ih fit reach req.
 change(derives G(And(subst_formula p(fixed Var))(subst_formula p C)))in funding.
 pose proof(and_left _ _ _ funding)as env0;rewrite fixed_sub in env0.
 pose(ambient:=and_right _ _ _ funding:derives G(subst_formula p C)).
 pose(b:=raw_banks _ p env0);pose(inc:=transitive _ _ _ _(sz _ _ b)(zw _ _ b)).
 pose(cp:=LookupBanks.copy _ _ b 0 10 ltac:(simpl;auto)ltac:(simpl;tauto)inc).
 pose(rr:=and_intro _ _ _ (cp _ _(original 0 _ _ eq_refl))(and_intro _ _ _ (cp _ _(original 1 _ _ eq_refl))(cp _ _(original 2 _ _ eq_refl)))).
 assert(data:packet G p a w)by exact(env0,req,rr,children 0 _ _ eq_refl,fit).
 pose(child:=ih 0 _ eq_refl).
 eapply(AbstractionView.inspect G p a w _ env0(and_left _ _ _ req));intros J f m t sh wire phys.
 rewrite answer_ren. pose(pp:=act f p);pose(aa:=act f a);pose(ww:=act f w).
 pose proof(m _ ambient)as fund;rewrite ArithmeticFormulaActions.rename_subst_formula in fund.
 pose proof(m _ model)as M;rewrite TypingViews.model_ren in M.
 pose(next:=LambdaRule.move _ _ _ _ _ _ m data).
 pose(I:=Body.body_ih _ _ _ _ _ _ m child).
 pose(r:=move_guard _ _ _ _ _ _ _ m reach).
 assert(write:derives J(answer pp(coords intro_lam aa)ww)).
 { eapply(supply J pp aa ww t _ fund M next r sh wire phys);intros K g v d loc guard.
   pose(p1:=act g pp);pose(a1:=act g aa);pose(w1:=act g ww);pose(t1:=classified(act g t)(d 5)).
   destruct(LambdaRule.move _ _ _ _ _ _ v next) as [[[[E P] rank] body] fits].
   pose proof(v _ sh)as S;rewrite shapes_ren in S.
   pose proof(v _ wire)as W;rewrite wires_ren in W.
   pose proof(v _ phys)as F;rewrite Branch.physical_ren in F.
   destruct loc as [site raw six declared shifted paid ur xr yr].
   destruct(Lambda.prepare K p1 a1 w1 t1(d 6)(d 0)(d 1)(d 2)(d 3)(d 4)
      E P S rank W F fits site raw six declared shifted paid ur xr yr) as [[ctx raised] visible].
   pose(out:=Body.with_raised R stable K p1 a1 w1 t1 E P S rank W ctx raised
      (Body.body_ih _ _ _ _ _ _ v I)guard fits visible).
   rewrite answer_ren;unfold answer,Invariant.rows,mapped;repeat rewrite head_ren by(cbn;auto 8);exact out. }
 unfold answer,Invariant.rows,mapped;repeat rewrite head_ren by(cbn;auto 8);exact write.
Qed.
Print Assumptions deduct.
