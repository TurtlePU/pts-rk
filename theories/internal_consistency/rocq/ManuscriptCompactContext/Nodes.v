(** Install the two telescope and two grade constructors from their literal
    fields. The donor's erased annotation and encoded grade survive the copy. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticContextConstructors ArithmeticContextInsertionSyntax ArithmeticCallSyntax
 ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticArgumentPruning ArithmeticTermTowerBounds.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingRows TypingProgram.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptCompactContext Require Import State.
From ManuscriptCompactContext Require Support.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation ext:=TypingProgram.extend.
Local Abbreviation b0 h:=(and_left _ _ _ h).
Local Abbreviation b1 h:=(and_left _ _ _(and_right _ _ _ h)).
Local Abbreviation b2 h:=(and_right _ _ _(and_right _ _ _ h)).
Lemma split_ext G z l r (ok:derives G(Le(ext l r)z)) :
 (derives G(Le l z)*derives G(Le r z))%type.
Proof. split;eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact ok|
 apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact ok]. Qed.

Section Builders.
Variables(G:list formula)(e:env)(F:derives G(frame e)).
Local Definition oldfit t(h:derives G(Le t(e 8))) := transitive _ _ _ _ h(Support.room _ _ _ (six_room _ _ F)0 ltac:(lia)).
Local Definition triple op n D E(h:Support.guard G(e 8)n D E)(tiny:ArithmeticTermTowerBounds.height(invoke op[Var 0;Var 1;Var 2])<=256)
 :=transitive _ _ _ _(Support.address _ _ _ _ _ _ h tiny)(Support.room _ _ _ (six_room _ _ F)256 ltac:(lia)).
Local Definition context_addr n D (d:derives G(Le n(e 8)))(s:derives G(Le D(e 8))):
 derives G(Le(invoke Context[n;D])(e 4)).
Proof.
 pose(x:=fun i=>nth i[n;D]Zero).
 pose proof(Workspace.pay _ (invoke Context[Var 0;Var 1])x(e 8)ltac:(vm_compute;lia)
 ltac:(intros [|[|i]];first[exact d|exact s|destruct i;apply zero]))as a;rewrite ArithmeticCallSyntax.invoke_subst in a.
 exact(transitive _ _ _ _ a(Support.room _ _ _ (raw_room _ _ F)256 ltac:(lia))).
Qed.

Lemma empty(h:derives G(bounds(e 8)Zero(atom GEmpty)(atom GEmpty))):
 derives G(output e true Zero(atom GEmpty)(atom GEmpty)).
Proof.
 apply and_intro.
 - apply(TypingRows.install _ _ _ _ _ ctx_nil (fun _=>Zero)(six _ _ F));try apply eq_reflexivity.
   + intros i bad;cbn in bad;exfalso;lia.
   + exact(triple Children _ _ _ ((b0 h,b1 h),b2 h)ltac:(vm_compute;lia)).
 - exact(ArithmeticContextConstructors.empty _ _ _ (dest _ _ F)(context_addr _ _ (b0 h)(b1 h))).
Qed.

Lemma cons n D E A c j y (h:derives G(bounds(e 8)(Succ n)(ext D A)(ext E j)))
 (pre:derives G(output e true n D E))(er:derives G(fact(e 1)(Succ(e 0))Code[n;A;y]))
 (num:derives G(fact(e 3)(Succ(e 2))Natural[c;j])):
 derives G(output e true(Succ n)(ext D A)(ext E j)).
Proof.
 pose(d:=ArithmeticCallBounds.forget_successor _ _ _ (b0 h));pose(types:=split_ext _ _ _ _ (b1 h));pose(grades:=split_ext _ _ _ _ (b2 h)).
 pose(copy:=Support.code _ _ _ _ _ _ _ _ _ _ _ _ _ (old _ _ F)(source _ _ F)(dest _ _ F)(six _ _ F)(raw_room _ _ F)(six_room _ _ F)d(snd types)er).
 pose(tag:=Support.numeral _ _ _ _ _ _ _ _ (old _ _ F)(dest _ _ F)(raw_room _ _ F)(snd grades)num).
 pose(sc:=Support.scope _ _ _ _ _ _ _ _ _ _ _ (old _ _ F)(source _ _ F)(dest _ _ F)(raw_room _ _ F)d(snd types)er).
 pose(v:=fun i=>nth i[n;D;E;A;c;j;y]Zero);apply and_intro.
 - apply(TypingRows.install _ _ _ _ _ ctx_cons v(six _ _ F)).
   + intros [|[|[|[|[|[|[|i]]]]]]] valid;try(cbv in valid;lia);
     first[exact(oldfit _ d)|exact(oldfit _ (fst types))|exact(oldfit _ (fst grades))|exact(oldfit _ (snd types))|
     exact(transitive _ _ _ _ (fst tag)(Support.room _ _ _ (six_room _ _ F)32 ltac:(lia)))|
     exact(oldfit _ (snd grades))|exact(Workspace.field _ _ _ _ _ 2 copy)].
   + exact(and_intro _ _ _ (b0 pre)(and_intro _ _ _ copy(eq_reflexivity _ _))).
   + exact(and_intro _ _ _ (snd tag)(eq_reflexivity _ _)).
   + apply eq_reflexivity.
   + exact(triple Children _ _ _ ((b0 h,b1 h),b2 h)ltac:(vm_compute;lia)).
 - exact(ArithmeticContextConstructors.extension _ _ _ _ _ _ (dest _ _ F)(and_right _ _ _ pre)sc(context_addr _ _ (b0 h)(b1 h))).
Qed.

Lemma newest E g (h:derives G(bounds(e 8)Zero(ext E g)g)):derives G(output e false Zero(ext E g)g).
Proof.
 pose(v:=fun i=>nth i[E;g]Zero).
 apply(TypingRows.install _ _ _ _ _ grade_zero v(six _ _ F));try apply eq_reflexivity.
 - intros [|[|i]] hi;first[exact(oldfit _ (fst(split_ext _ _ _ _ (b1 h))))|exact(oldfit _ (b2 h))|cbv in hi;lia].
 - exact(triple Maximum _ _ _ ((b1 h,b0 h),b2 h)ltac:(vm_compute;lia)).
Qed.
Lemma older E g i j (h:derives G(bounds(e 8)(Succ i)(ext E g)j))(prev:derives G(output e false i E j)):
 derives G(output e false(Succ i)(ext E g)j).
Proof.
 pose(v:=fun k=>nth k[E;g;i;j]Zero);pose(split:=split_ext _ _ _ _ (b1 h)).
 apply(TypingRows.install _ _ _ _ _ grade_next v(six _ _ F));try apply eq_reflexivity.
 - intros [|[|[|[|k]]]] hi;first[exact(oldfit _ (fst split))|exact(oldfit _ (snd split))|
   exact(oldfit _ (ArithmeticCallBounds.forget_successor _ _ _ (b0 h)))|exact(oldfit _ (b2 h))|cbv in hi;lia].
 - exact(and_intro _ _ _ prev(eq_reflexivity _ _)).
 - exact(triple Maximum _ _ _ ((b1 h,b0 h),b2 h)ltac:(vm_compute;lia)).
Qed.
End Builders.
Print Assumptions cons.
