(** Both application children inherit the unchanged replacement. The bound
    on the encoded field list pays both old child keys at one predecessor. *)
From Stdlib Require Import List Lia Arith.Compare_dec Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticEquality ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptPassCertificateCost Require Double Physical.
From ManuscriptDeletionWalk Require Import Invariant Services Child ApplicationData ApplicationChildren.
From ManuscriptRetainedChain Require Reached.
From ManuscriptReachInduction Require State.
From ManuscriptApplicationEntry Require View.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Theorem child G p a w t h fn (s:Reached.site G p(View.head a)w)(kids:View.kids G p a)
 (data:derives G(details p a w t))(pred:derives G(Eq(w 15)(Succ h))):
 Reached.site G p(ApplicationData.child fn a)(View.state fn a w t h).
Proof.
 pose(env:=Reached.fixed s). pose(parent:=and_left _ _ _ (Reached.service s)).
 pose(fund:=and_right _ _ _ parent). pose(d:=Succ(w 14)).
 pose(fields:=oldfn a).
 assert(hit:nth_error fields (if fn:bool then 6 else 7)=Some(ApplicationData.child fn a 0)) by(destruct fn;reflexivity).
 pose(slot:=transitive _ _ _ _ (Physical.field_le G fields _ _ hit)(Physical.mass_le G fields)).
 assert(key:le G(node CApplication fields)(Q(w 15)))by(part fund).
 pose(bound:=right_equality _ _ _ _(exponential _ _ _ (exponential _ _ _ pred))key).
 pose(small:=transitive _ _ _ _ slot(Double.pair_child G h(atom CApplication)(codes fields)false bound)).
 assert(base:le G(p 20)(Q d))by(eapply transitive;[exact(and_left _ _ _ fund)|apply(Double.bump 1)]).
 assert(op:le G(w 9)(Q d))by(eapply transitive;[exact(and_left _ _ _(and_right _ _ _ fund))|apply(Double.bump 1)]).
 assert(space:le G(Q(Double.score d h))(ArithmeticTermTowerBounds.iterate 32(p 21))).
 { eapply transitive;[apply Double.mono|exact(and_right _ _ _(and_right _ _ _(and_right _ _ _ fund)))].
   eapply right_equality with(t:=Storage.steps 7(Double.score d h));[|apply Physical.steps_grow].
   eapply transitivity;[apply symmetry,Double.step|].
   unfold Double.score;apply addition_right,multiplication_right,symmetry,pred. }
 pose(limit:=receiver _ p 11 _ eq_refl env).
 pose(score:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 2 G(Double.score d h))(transitive _ _ _ _ space limit)).
 assert(req:derives G(Invariant.inputs p(ApplicationData.child fn a)(View.state fn a w t h))).
 { apply and_intro;[exact(ApplicationChildren.prepare G fn p a w t env(and_left _ _ _ parent)data)|].
   exact(and_intro _ _ _ base(and_intro _ _ _ op(and_intro _ _ _ small space))). }
 constructor;[exact(Reached.ambient s)|exact env|exact(Reached.old s)| | |apply eq_reflexivity|].
 - destruct fn;[exact(kids 0 _ _ eq_refl)|exact(kids 1 _ _ eq_refl)].
 - apply and_intro;[exact req|].
   eapply(State.step G p(View.head a)w _ _).
   + intros i lim;destruct fn;destruct i as [|[|[|[|i]]]];try lia;reflexivity.
   + intros i lim;destruct i as [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]];try lia;reflexivity.
   + pose proof(child_code G CApplication fields (if fn then 6 else 7) ltac:(apply nth_error_Some;rewrite hit;discriminate))as strict.
     rewrite(nth_error_nth fields _ Zero hit)in strict;exact strict.
   + exact req.
   + exact(and_right _ _ _(Reached.service s)).
 - intros i hi;destruct(lt_dec i 14)as [visible|late].
   + replace(View.state fn a w t h i)with(ApplicationData.state fn a w t i)
      by(unfold View.state,Child.priced;do 14(destruct i;[reflexivity|]);lia).
     destruct(Nat.eq_dec i 9)as [->|ne];[exact(Reached.fits s 9 ltac:(lia))|].
     exact(ApplicationChildren.fit _ fn _ _ _ _ env data(Reached.fits s)i visible ne).
   + destruct(Nat.eq_dec i 14)as [->|ne];[|replace i with 15 by lia].
     * exact(transitive _ _ _ _ (Double.operand G d h)score).
     * exact(transitive _ _ _ _ (Double.source G d h)score).
Qed.
Print Assumptions child.
