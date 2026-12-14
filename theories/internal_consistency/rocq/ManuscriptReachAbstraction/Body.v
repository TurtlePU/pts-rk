(** Assemble the retained lambda from its single physical child. The guard
    is established on the certificate opened by weakening. Funding changes
    only the last two credit registers before the child is called. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFusedSymbolicVectorClock
 ArithmeticCallBounds ArithmeticPairSquaring ArithmeticBinaryConstructors.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptProbeTelescope Require TypingInduction WeakRows.
From ManuscriptOperandWeakening Require Result.
From ManuscriptDeletionWalk Require Import Invariant Services Rules Child Abstraction Binder.
From ManuscriptReachCalls Require Call.
From ManuscriptDeletionReach Require Request.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).
Local Abbreviation ext := TypingProgram.extend.

Definition stable R := forall p x w d h,
  Request.test R p x (Child.priced w d h) = Request.test R p x w.

Lemma body_ren a f i : rn f (body_row a i) = body_row (act f a) i.
Proof. unfold body_row; rewrite WeakRows.reg_ren; unfold child_fields; cbn [map rename_term].
 unfold ext; rewrite !ArithmeticBinaryConstructors.binary_rename; reflexivity. Qed.

Lemma body_ih G J f R p a (m:moves G J f) (ih:derives G(Request.goal R p(body_row a))) :
 derives J(Request.goal R (act f p)(body_row(act f a))).
Proof.
 pose proof(m _ ih) as moved; rewrite Request.goal_ren in moved.
 eapply (eq_rect _ (derives J) moved _); apply ArithmeticFusedSymbolicVectorClock.value_ext;
   [reflexivity|intros; apply body_ren].
Qed.
Lemma assemble R (stable_price:stable R) G p a w t
 (env:derives G(fixed p))(parent:derives G(inputs p(coords intro_lam a)w))(view:derives G(shapes a w t))
 (rank:derives G(ranks p a))(fits:forall i,i<16->derives G(Le(w i)(p 25)))
 (lift:derives G(Le(t 8)(ArithmeticPairSquaring.square(w 9))))
 (IH:derives G(Request.goal R p(body_row a)))(site:derives G(Request.test R p(body_row a)(state a w t)))(body_request:derives G(request p(body_row a)(state a w t)))
 (visible:forall i,i<14->i<>9->derives G(Le(state a w t i)(p 25))):derives G(answer p(coords intro_lam a)w).
Proof.
 assert (call:derives G(answer p(body_row a)(state a w t))).
 { refine(Call.with_credit G p(coords intro_lam a)w(body_row a)(state a w t)CAbstraction
    [a 3;a 4;a 5;a 6;a 7;a 8]5 env(and_right _ _ _ parent)eq_refl eq_refl lift _ body_request(eq_reflexivity _ _)visible).
   intros J f m d h; cbv zeta; intros zero fit req. pose proof(m _ IH)as child; rewrite Request.goal_ren in child.
   eapply(Request.invoke _ _ _ _ _ child zero fit);[rewrite stable_price|exact req].
   pose proof(m _ site)as guard; rewrite Request.test_ren in guard; exact guard. }
 eapply(Child.open_answer _ _ _ _ _ call);intros J f m q child;rewrite answer_ren.
 pose(pp:=mapped(rn f)p);pose(aa:=mapped(rn f)a);pose(ww:=mapped(rn f)w);pose(tt:=mapped(rn f)t).
 pose proof(m _ env)as services;rewrite fixed_ren in services.
 pose proof(m _ view)as shape;rewrite shapes_ren in shape. pose proof(m _ rank)as grades;rewrite ranks_ren in grades.
 pose proof(m _ parent)as incoming;unfold inputs in incoming;cbn[rename_formula]in incoming;rewrite request_ren,credit_ren in incoming.
 assert(par:derives J(inputs pp(coords intro_lam aa)ww)).
 { unfold inputs,request,sizes,credit,frame,cut,mapped in incoming|-*;repeat rewrite head_ren in incoming by(cbn;auto 8);exact incoming. }
 assert(found:derives J(Invariant.rows pp(body_row aa)(state aa ww tt)q)).
 { unfold Invariant.rows,mapped in child;repeat rewrite state_ren in child;exact child. }
 pose(out:=post J pp aa ww tt q services par shape grades(fun i hi=>m _ (fits i hi))(m _ lift)found).
 unfold answer,Invariant.rows,mapped;repeat rewrite head_ren by(cbn;auto 8);exact out.
Qed.
Theorem with_raised R (stable_price:stable R) G p a w t
 (env:derives G(fixed p))(parent:derives G(inputs p(coords intro_lam a)w))
 (view:derives G(shapes a w t))(r:derives G(ranks p a))(wire:derives G(wires p a w t))
 (ctx:derives G(frame p(body_row a)(Abstraction.state a w t)))(raised:derives G(lifted p a w t))
 (ih:derives G(Request.goal R p(body_row a)))
 (reach:forall J f, moves G J f -> forall q,
   derives J(Le q (ArithmeticPairSquaring.square(rn f(w 9)))) ->
   derives J(Request.test R(act f p)(body_row(act f a))
     (Abstraction.state(act f a)(act f w)(witness(act f t)q))))(fits:forall i,i<16->derives G(Le(w i)(p 25)))
 (visible:forall i,i<14->i<>9->derives G(Le(Abstraction.state a w t i)(p 25))):
 derives G(answer p(coords intro_lam a)w).
Proof.
 eapply(Result.open_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ raised);intros J f m q sq op.
 rewrite answer_ren;pose(pp:=mapped(rn f)p);pose(aa:=mapped(rn f)a);pose(ww:=mapped(rn f)w);pose(tt:=witness(mapped(rn f)t)q).
 pose proof(m _ env)as E;rewrite fixed_ren in E.
 assert(P:derives J(inputs pp(coords intro_lam aa)ww)).
 { pose proof(m _ parent)as z;unfold inputs in z;cbn[rename_formula]in z;rewrite request_ren,credit_ren in z.
   unfold inputs,request,sizes,credit,frame,cut,mapped in z|-*;repeat rewrite head_ren in z by(cbn;auto 8);exact z. }
 pose proof(m _ view)as V;rewrite shapes_ren in V. pose proof(m _ r)as rank;rewrite ranks_ren in rank.
 pose proof(m _ wire)as W;rewrite wires_ren in W.
 assert(F:derives J(frame pp(body_row aa)(Abstraction.state aa ww tt))).
 { pose proof(m _ ctx)as z;rewrite frame_ren in z;unfold frame,mapped in z;repeat rewrite state_ren in z.
   unfold body_row,child_fields,TypingInduction.regs in z;cbn[nth]in z;unfold ext in z;rewrite !ArithmeticBinaryConstructors.binary_rename in z;exact z. }
 unfold ext in op;rewrite !ArithmeticBinaryConstructors.binary_rename in op.
 pose(data:=body_input J pp aa ww tt E(and_left _ _ _ P)V rank W F op).
 pose(I:=body_ih G J f R p a m ih).
 pose(site:=reach J f m q sq).
 assert(fit:forall i,i<14->i<>9->derives J(Le(Abstraction.state aa ww tt i)(pp 25))).
 { intros i hi neq;pose proof(m _ (visible i hi neq))as h;cbn[rename_formula]in h;rewrite state_ren in h.
   destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]];try lia;exact h. }
 pose(endp:=assemble R stable_price J pp aa ww tt E P V rank(fun i h=>m _ (fits i h))sq I site data fit).
 unfold answer,Invariant.rows,mapped;repeat rewrite head_ren by(cbn;auto 8);exact endp.
Qed.
Print Assumptions with_raised.
