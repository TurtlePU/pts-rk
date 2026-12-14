(** Pay a recursive typing call at an actual field of the parent code.
    Its raised operand may have been produced by all-six insertion. *)
From Stdlib Require Import List Lia Arith.Compare_dec Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSymbolicVectorClock ArithmeticPairSquaring ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses.
From ManuscriptArithmeticTyping Require Import TypingViews TypingProgram.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptCertificateShells Require Funding.
From ManuscriptPassCertificateCost Require Physical Double.
From ManuscriptDeletionWalk Require Import Invariant Services.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation Q:=Double.ceiling.
Definition priced(w:env)d h i:=match i with 14=>d|15=>h|_=>w i end.
Local Ltac section_of a:=first[exact a|exact(and_left _ _ _ a)|let r:=constr:(and_right _ _ _ a)in section_of r].
Theorem field G p parent previous x w tag fields slot
 (env:derives G(fixed p))(fund:derives G(credit p parent previous))
 (layout:parent 0=node tag fields)(member:nth_error fields slot=Some(x 0))
 (lift:derives G(Le(w 9)(ArithmeticPairSquaring.square(previous 9))))
 (IH:derives G(goal p x))(request0:derives G(request p x w))(z:derives G(Eq(w 0)Zero))
 (fit:forall i,i<14->i<>9->derives G(Le(w i)(p 25))):derives G(answer p x w).
Proof.
 pose(inside:=transitive _ _ _ _ (Physical.field_le G fields slot (x 0) member)(Physical.mass_le G fields)).
 assert(source:derives G(Le(node tag fields)(Q(previous 15))))by(rewrite <-layout;section_of fund).
 eapply(Funding.descend G(p 21)(p 20)(previous 9)(w 9)(previous 14)(previous 15)
 (atom tag)(codes fields)false(x 0)_ source inside ltac:(section_of fund) ltac:(section_of fund)lift ltac:(section_of fund)).
 intros J f mv h base op key space;rewrite Invariant.answer_ren.
 pose(pp:=mapped(rn f)p);pose(xx:=mapped(rn f)x);pose(ww:=mapped(rn f)w);pose(d:=Succ(rn f(previous 14))).
 pose(v:=priced ww d h).
 pose proof(mv _ IH)as child;unfold goal in child;rewrite ArithmeticFusedSymbolicVectorClock.value_ren in child.
 pose proof(mv _ request0)as req;rewrite request_ren in req.
 pose proof(mv _ (receiver _ p 11 _ eq_refl env))as cap;cbn[rename_formula]in cap;rewrite ArithmeticTermTowerBounds.iterate_rename in cap.
 pose(score_fit:=transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 2 J(Double.score d h))(transitive _ _ _ _ space cap)).
 apply(Invariant.invoke J pp xx v child(mv _ z)).
 - intros i hi;destruct (lt_dec i 14)as [small|big].
   + replace(v i)with(ww i)by(destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]];try reflexivity;lia).
     destruct (Nat.eq_dec i 9)as [->|ne];[|exact(mv _ (fit i small ne))].
     exact(transitive _ _ _ _(transitive _ _ _ _ op(Double.mono _ _ _(Double.operand J d h)))(transitive _ _ _ _ space cap)).
   + assert(i=14 \/ i=15)by lia;destruct (Nat.eq_dec i 14)as [->|ne];[|replace i with 15 by lia].
     * exact(transitive _ _ _ _(Double.operand J d h)score_fit).
     * exact(transitive _ _ _ _(Double.source J d h)score_fit).
 - apply and_intro;[exact req|];exact(and_intro _ _ _ base(and_intro _ _ _ op(and_intro _ _ _ key space))).
Qed.
Theorem open_answer G p x w Z(d:derives G(answer p x w))
 (use:forall J f,moves G J f->forall q,derives J(Invariant.rows(mapped(rn f)p)(mapped(rn f)x)(mapped(rn f)w)q)->
 derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact d|].
 match goal with |-derives (?A::?J) _=>exact(use _ S(ArithmeticSourceModelWitnesses.under_binder G A)(Var 0)(and_right _ _ _(here J A)))end. Qed.
Print Assumptions field.
