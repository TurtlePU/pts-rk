(** Install the six-rule context at its literal transformed declaration and
    selected numerical grade. An earlier six-rule typing of that declaration
    supplies both the prefix Children row and its ternary Code erasure. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticCallSyntax ArithmeticTermTowerBounds.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingRows TypingProgram TypingViews GradeInduction.
From ManuscriptFormedBinder Require FormationChoice.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptCompactGuards Require Guards.
From ManuscriptCompactContext Require Support Recovery.
From ManuscriptProbeTelescope Require TypedContext.
From ManuscriptDeletionSeed Require SeedTyping.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row W P:=(fact P(Succ W)).
Local Abbreviation raw W P:=(ArithmeticCheckerFacts.model W P(Succ W)).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rn:=rename_term.
Local Abbreviation wf:=VariablePremises.wf.

Definition fits G z n D E A g:=Workspace.small G(fun i=>nth i[n;D;E;A;g]Zero)z.
Lemma make G z W P V K n D E A g k y
 (model0:derives G(TypingProgram.model V P(Succ W)K))(room:le G(Support.width z)V)
 (size:fits G z n D E A g)(prefix:derives G(wf V K n D E))(erased:derives G(row V K Code[n;A;y]))
 (num:derives G(row W P Natural[k;g]))(kfit:le G k V):
 derives G(wf V K(Succ n)(ext D A)(ext E g)).
Proof.
 pose(env:=fun i=>nth i[n;D;E;A;k;g;y]Zero).
 pose(raise:=fun a (h:le G a z)=>transitive _ _ _ _ h
   (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 320 G z)room)).
 apply(TypingRows.install G V P(Succ W)K ctx_cons env model0).
 - intros [|[|[|[|[|[|[|j]]]]]]] lim;first[exact(raise _ (size 0))|exact(raise _ (size 1))|exact(raise _ (size 2))|
   exact(raise _ (size 3))|exact kfit|exact(raise _ (size 4))|exact(Workspace.field _ _ _ _ _ 2 erased)|cbv in lim;lia].
 - exact(and_intro _ _ _ prefix(and_intro _ _ _ erased(eq_reflexivity _ _))).
 - exact(and_intro _ _ _ num(eq_reflexivity _ _)).
 - apply eq_reflexivity.
 - pose proof(Workspace.pay G(invoke Children[Succ(Var 0);ext(Var 1)(Var 3);ext(Var 2)(Var 4)])
    (fun i=>nth i[n;D;E;A;g]Zero) z ltac:(vm_compute;lia) size)as cost.
   rewrite ArithmeticCallSyntax.invoke_subst in cost;cbn [map]in cost;rewrite !ArithmeticContextInsertionSyntax.binary_subst in cost.
   exact(transitive _ _ _ _ cost(Support.room _ _ _ room 256 ltac:(lia))).
Qed.

Theorem from_code G z t tags d C T A g W P V K n D E y
 (orig:derives G(raw(t 0)(t 1)))(dest:derives G(raw W P))(six:derives G(TypingProgram.model V P(Succ W)K))
 (rw:le G(Support.width z)W)(sw:le G(Support.width z)V)(size:fits G z n D E A g)
 (prefix:derives G(wf V K n D E))(erased:derives G(row V K Code[n;A;y]))
 (choice:FormationChoice.selected G t tags d C T A g):
 derives G(wf V K(Succ n)(ext D A)(ext E g)).
Proof.
 destruct choice as [p ac marks h form hm paid].
 destruct(Support.numeral G(t 0)(t 1) W P z ac g orig dest rw(size 4)(and_left _ _ _(and_right _ _ _ form)))as [digit num].
 exact(make _ _ _ _ _ _ _ _ _ _ _ _ _ six sw size prefix erased num
  (transitive _ _ _ _ digit(Support.room _ _ _ sw 32 ltac:(lia)))).
Qed.

Theorem from_typing G z t tags d C T A g W P V K n D E U R S H c F j
 (origin:derives G(raw(t 0)(t 1)))(donor:derives G(raw U R))(typed_model:derives G(TypingProgram.model S R(Succ U)H))
 (dest:derives G(raw W P))(six:derives G(TypingProgram.model V P(Succ W)K))
 (rw:le G(Support.width z)W)(sw:le G(Support.width z)V)(size:fits G z n D E A g)
 (typing:derives G(GradeInduction.typed S H n D E c A F j))(choice:FormationChoice.selected G t tags d C T A g):
 derives G(wf V K(Succ n)(ext D A)(ext E g)).
Proof.
 pose(prior:=TypedContext.from_typing _ _ _ _ _ _ _ _ _ _ _ _ typed_model typing).
 pose(pre:=Recovery.copy _ _ _ _ _ _ _ _ _ _ _ _ _ donor typed_model dest six rw sw(size 0)(size 1)(size 2)prior).
 destruct choice as [p ac marks ht fm hm price].
 destruct(Support.numeral _ _ _ _ _ _ _ _ origin dest rw(size 4)(and_left _ _ _(and_right _ _ _ fm)))as [digit number].
 pose(kn:=transitive _ _ _ _ digit(Support.room _ _ _ sw 32 ltac:(lia))).
 eapply(SeedTyping.from_typing G S H U R n D E c A F j _ donor typed_model typing).
 intros J f mv0 source code y raw0 six0 _ source_row;rewrite VariablePremises.wf_ren;cbn [rn];rewrite !ArithmeticBinaryConstructors.binary_rename.
 pose proof(mv0 _ dest)as dest1;rewrite model_rename in dest1.
 pose proof(mv0 _ six)as six1;rewrite TypingViews.model_ren in six1.
 pose proof(mv0 _ pre)as prev;rewrite VariablePremises.wf_ren in prev.
 pose proof(mv0 _ number)as num;rewrite fact_rename in num.
 pose proof(mv0 _ rw)as raw_room;pose proof(mv0 _ sw)as six_room;cbn [rename_formula]in raw_room,six_room.
 unfold Support.width in raw_room,six_room;rewrite ArithmeticTermTowerBounds.iterate_rename in raw_room,six_room.
 pose(nf:=mv0 _ (size 0));pose(af:=mv0 _ (size 3)).
 pose(er:=Guards.code J _ _ _ _ _ _ _ _ (rn f z)(rn f n)(rn f A)y raw0 six0 dest1 six1
  (Support.room _ _ _ raw_room 290 ltac:(lia))(Support.room _ _ _ six_room 290 ltac:(lia))nf af source_row).
 assert(sized:fits J(rn f z)(rn f n)(rn f D)(rn f E)(rn f A)(rn f g)).
 { intros [|[|[|[|[|i]]]]];first[exact(mv0 _ (size 0))|exact(mv0 _ (size 1))|exact(mv0 _ (size 2))|
 exact(mv0 _ (size 3))|exact(mv0 _ (size 4))|destruct i;apply zero]. }
 exact(make _ _ _ _ _ _ _ _ _ _ _ _ _ six1 six_room sized prev er num(mv0 _ kn)).
Qed.
Print Assumptions from_code.
Print Assumptions from_typing.
