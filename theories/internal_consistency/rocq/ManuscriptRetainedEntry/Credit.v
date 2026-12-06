(** Reprice the actual recursive request. The source clock loses precisely
    one level while weakening the chosen operand gains one level. *)
From Stdlib Require Import List Lia Arith.Compare_dec Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticPairSquaring.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingViews TypingProgram.
From ManuscriptPassCertificateCost Require Double Nested Physical.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptDeletionReach Require Request.
From ManuscriptReachInduction Require State.
From ManuscriptDeletionWalk Require Import Invariant Services Rules Child Abstraction.
From ManuscriptRetainedEntry Require View Carry.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation st:=Abstraction.state.
Definition state a w t h:=Child.priced(st a w t)(Succ(w 14))h.
Record funded G p a w t h:Type:=Funded {
 predecessor:derives G(Eq(w 15)(Succ h));
 zero:derives G(Eq(state a w t h 0)Zero);
 fits:forall i,i<16->le G(state a w t h i)(p 25);
 inputs:derives G(Invariant.inputs p(body_row a)(state a w t h));
 guard:derives G(Request.test State.formula p(body_row a)(state a w t h))
}.
Arguments predecessor {_ _ _ _ _ _}. Arguments zero {_ _ _ _ _ _}. Arguments fits {_ _ _ _ _ _}.
Arguments inputs {_ _ _ _ _ _}. Arguments guard {_ _ _ _ _ _}.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Theorem from_view G p a w t Z (entry:View.data G p a w t)
 (use:forall J f,moves G J f->forall h,View.data J(act f p)(act f a)(act f w)(act f t)->
   funded J(act f p)(act f a)(act f w)(act f t)h->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(env0:=fst(fst(fst(fst(View.parent entry))))).
 pose(fund:=and_right _ _ _(snd(fst(fst(fst(View.parent entry)))))).
 pose(fields:=[a 3;a 4;a 5;a 6;a 7;a 8]).
 pose(slot:=transitive _ _ _ _(Physical.field_le G fields 5 (a 8) eq_refl)(Physical.mass_le G fields)).
 assert(key:le G(node CAbstraction fields)(Q(w 15)))by(part fund).
 eapply(Nested.peel G(w 15)(atom CAbstraction)(codes fields)Z key).
 intros J f m h count _ bound.
 pose(pp:=act f p);pose(aa:=act f a);pose(ww:=act f w);pose(tt:=act f t).
 pose(site:=Carry.site _ _ _ _ _ _ _ m entry);pose(view:=View.observed site).
 pose(d:=Succ(ww 14)).
 assert(base:le J(pp 20)(Q d)).
 { eapply transitive;[exact(m _ (and_left _ _ _ fund))|apply(Double.bump 1)]. }
 assert(op:le J(tt 8)(Q d)).
 { eapply Nested.square;[exact(m _ (and_left _ _ _(and_right _ _ _ fund)))|exact(View.square view)]. }
 pose(body:=transitive _ _ _ _ (m _ slot)bound).
 assert(space:le J(Q(Double.score d h))(it 32(pp 21))).
 { pose proof(m _ (and_right _ _ _(and_right _ _ _(and_right _ _ _ fund))))as cap.
   change(le J(Q(Double.score(rn f(w 14))(rn f(w 15))))(rn f(it 32(p 21))))in cap;rewrite ArithmeticTermTowerBounds.iterate_rename in cap.
   eapply transitive;[apply Double.mono|exact cap].
   eapply right_equality with(t:=Storage.steps 7(Double.score d h));[|apply Physical.steps_grow].
   eapply transitivity;[apply symmetry,Double.step|].
   unfold Double.score;apply addition_right,multiplication_right,symmetry,count. }
 pose(limit:=receiver _ pp 11 _ eq_refl(fst(fst(fst(fst(View.parent site)))))).
 pose(score:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 2 J(Double.score d h))(transitive _ _ _ _ space limit)).
 apply(use J f m h site);constructor;[exact count|apply eq_reflexivity| | |].
 - intros i hi;change(le J(state aa ww tt h i)(pp 25));destruct(lt_dec i 14)as [small|big].
   + replace(state aa ww tt h i)with(st aa ww tt i)by(destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]];try reflexivity;lia).
     destruct(Nat.eq_dec i 9)as [->|ne];[|exact(View.visible view i small ne)].
     exact(transitive _ _ _ _ (transitive _ _ _ _ op(Double.mono _ _ _(Double.operand J d h)))(transitive _ _ _ _ space limit)).
   + assert(i=14 \/ i=15)by lia;destruct(Nat.eq_dec i 14)as [->|ne];[|replace i with 15 by lia].
     * exact(transitive _ _ _ _ (Double.operand J d h)score).
     * exact(transitive _ _ _ _ (Double.source J d h)score).
 - exact(and_intro _ _ _ (View.request view)(and_intro _ _ _ base(and_intro _ _ _ op(and_intro _ _ _ body space)))).
 - unfold state;rewrite State.stable;exact(View.reached view).
Qed.
Print Assumptions from_view.
