(** Install the conversion itself from the two renewed physical fields.
    The signed field uses a zero trace key, the typed field the live operand. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticPairSquaring ArithmeticSourceModelWitnesses.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassCertificateCost Require Rewrite Pricing Nested Double.
From ManuscriptCertificateShells Require Constructors.
From ManuscriptOperandWeakening Require Install Conversion.
From ManuscriptDeletionWalk Require Import Invariant Rules Services.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation cv:=SubjectTags.conversion_case.
Local Abbreviation square:=ArithmeticPairSquaring.square.
Definition child(a:env):=TypingInduction.regs[a 0;a 1;a 2;a 5;a 7;a 3;a 8].
Definition args(w:env) C i:=match i with 0=>Zero|13=>C|_=>w i end.
Definition dst(a w:env) C q r x y i:=nth i[w 1;w 3;w 4;C;w 13;q;r;w 11;a 8;x;y]Zero.
Ltac part z:=first[exact z|exact(and_left _ _ _ z)|let r:=constr:(and_right _ _ _ z) in part r].
Local Ltac collect:=repeat match goal with |-Install.fit _ _ (_::_)=>apply Conversion.cons_fit | |-Install.fit _ _ []=>exact(Conversion.nil_fit _ _)end.
Theorem post G p a w C q r x y
 (fixed0:derives G(fixed p))(parent:derives G(inputs p(coords conversion a)w))
 (bounds:forall i,i<16->derives G(Le(w i)(p 25)))
 (size:derives G(Le C(p 20)))(ex:derives G(Le x(p 22)))(ey:derives G(Le y(p 22)))
 (left:derives G(fact(p 15)(Succ(p 14))Code[w 1;C;x]))
 (right:derives G(fact(p 15)(Succ(p 14))Code[w 1;w 13;y]))
 (eqn:derives G(fact(p 15)(Succ(p 14))Tree[w 1;r;x;y]))
 (renewed:derives G(Rewrite.row(p 23)(p 24)(p 20)Zero(a 6)r))
 (typed:derives G(Invariant.rows p(child a)(args w C)q)):
 derives G(answer p(coords conversion a)w).
Proof.
 pose(fund:=and_right _ _ _ parent). pose(req:=and_left _ _ _ parent).
 pose(sz:=and_left _ _ _ req). pose(d:=dst a w C q r x y).
 pose(tab:=receiver _ p 3 _ eq_refl fixed0).
 pose(keys:=fun i=>match i with 5=>w 9|_=>Zero end).
 pose(sq:=ArithmeticPairSquaring.lower G(w 9)).
 pose(trace:=Constructors.typing G(p 21)(p 23)(p 24)(p 20)(w 9)(w 14)(w 15) cv a d keys
  tab(receiver _ p 6 _ eq_refl fixed0)ltac:(part fund)ltac:(part fund)ltac:(part fund)ltac:(part fund)
  (tt,(size,(and_right _ _ _(and_right _ _ _(and_right _ _ _ sz)),
      ((sq,and_right _ _ _ typed),((zero _ _,renewed),tt)))))).
 pose(cost:=Nested.accepted _ _ _ _ _ _ _ _ _ tab trace ltac:(part fund) ltac:(part fund) ltac:(part fund)).
 pose(out:=transitive _ _ _ _ (transitive _ _ _ _ cost ltac:(part fund))(receiver _ p 8 _ eq_refl fixed0)).
 pose(qfit:=transitive _ _ _ _(Pricing.by_slot G cv d 5 2 eq_refl)out).
 pose(rfit:=transitive _ _ _ _(Pricing.by_slot G cv d 6 3 eq_refl)out).
 pose(fit:=fun i(hi:i<16)=>transitive _ _ _ _(bounds i hi)(receiver _ p 9 _ eq_refl fixed0)).
 pose(cf:=transitive _ _ _ _(Pricing.by_slot G cv d 3 0 eq_refl)out).
 pose(grade:=and_left _ _ _ sz). pose(sub:=and_left _ _ _ typed).
 apply(put G p(coords conversion a)w(Pricing.written cv d));apply and_intro;[|exact trace].
 apply and_intro.
 - apply(Install.typing _ _ _ _ _(p 22)conversion d(receiver _ p 0 _ eq_refl fixed0)(receiver _ p 4 _ eq_refl fixed0)).
   + apply Install.at_field;collect;first[exact ex|exact ey|exact qfit|exact rfit|exact cf|exact grade|apply fit;lia].
   + change(Install.fit G(p 22)[w 1;w 3;w 4;Pricing.written cv d;w 11;w 13;a 8]);collect;
       first[exact out|exact grade|apply fit;lia].
   + cbn;auto 8.
   + exact(and_intro _ _ _ (and_left _ _ _ sub)(and_intro _ _ _ left(and_intro _ _ _ right(and_intro _ _ _ eqn(eq_reflexivity _ _))))).
   + apply eq_reflexivity.
 - apply(Install.label _ _ _(p 22)cv(fun i=>nth i[C;w 13;q;r;w 12]Zero)
        (receiver _ p 1 _ eq_refl fixed0)(receiver _ p 5 _ eq_refl fixed0)).
   + apply Install.at_field;collect;first[exact cf|exact qfit|exact rfit|apply fit;lia].
   + change(Install.fit G(p 22)[Pricing.written cv d;w 12]);collect;first[exact out|apply fit;lia].
   + exact(and_intro _ _ _(and_right _ _ _ sub)(eq_reflexivity _ _)).
Qed.
Print Assumptions post.
