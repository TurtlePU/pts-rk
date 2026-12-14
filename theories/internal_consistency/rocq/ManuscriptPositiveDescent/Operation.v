(** One structural induction on the old subject. Every recursive premise
    is strictly below the subject code, independently of the cutoff and
    the replacements passed through the binder. *)
From Stdlib Require Import List Lia.
From ManuscriptPositiveDescent Require Import Nodes CapRaw OperationRows.
From ManuscriptPositiveDescent Require Compound Leaves.
From ManuscriptDegreeDescent Require Import Rehead DegreeCaps StayedLambda.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation L:=and_left. Local Abbreviation R:=and_right.
Local Ltac rec_peak peak rec i:=let old:=constr:(rec i _ _ eq_refl) in
 eapply(Nodes.move _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(eq_reflexivity _ _)(eq_reflexivity _ _)peak old).
Lemma step G sub b (lifted:raised_images sub) e s h x j u v t y
 (M:derives G(needed e))(I:derives G(past(both 7(schema sub))e s))
 (C:derives G(cap(e 0)(e 1)s h x(e 4)))(E:derives G(eligible b x(e 4)))
 (U:derives G(images sub(e 0)(e 1)(e 2)(e 4)u v))
 (X:derives G(action sub(e 2)(e 3)j u s t))(Y:derives G(action sub(e 2)(e 3)j v h y)):
 derives G(cap(e 0)(e 1)t y(limit b(e 2)(e 4))(e 4)).
Proof.
 eapply(DegreeCaps.inspect _ _ _ _ _ _ _ _ _ _ (L _ _ _ M) C);intros i J f a mv F guard rec raw.
 pose(w:=act f e);pose proof(mv _ M)as md;unfold needed in md;rewrite ready_ren in md.
 pose proof(mv _ X)as xx;pose proof(mv _ Y)as yy;rewrite action_ren in xx,yy.
 pose(xx':=CapRaw.source _ _ _ _ _ _ _ _ _ (symmetry _ _ _(F 0)) xx).
 pose(yy':=CapRaw.source _ _ _ _ _ _ _ _ _ (symmetry _ _ _(F 1)) yy).
 pose proof(mv _ I)as ih;rewrite past_ren in ih.
 pose proof(mv _ U)as img;rewrite images_ren in img.
 pose proof(F 2)as head;pose proof(F 3)as peak;rewrite entry in head,peak.
 rewrite cap_ren,limit_ren;destruct i.
 - exact(Leaves.sort J sub b w _ _ _ _ _ _ md xx' yy').
 - exact(Leaves.variable J sub b w _ _ _ _ _ _ md img xx' yy').
 - exact(Leaves.product J sub b w _ _ _ _ _ _ _ md xx' yy').
 - eapply(Compound.lam J sub b lifted w (rn f s));[exact md|exact ih| | | | |exact img|exact xx'|exact yy'].
   + eapply right_equality;[exact(F 0)|apply ArithmeticBinaryConstructors.second_bound].
   + rec_peak peak rec 0.
   + apply and_intro;[exact(raw 0 _ _ eq_refl)|apply and_intro;[exact(raw 1 _ _ eq_refl)|exact(raw 2 _ _ eq_refl)]].
   + destruct b;[eapply transitive;[eapply right_equality;[exact head|exact guard]|exact(mv _ E)]|
      exact(Workspace.field _ _ _ _ _ 2(raw 2 _ _ eq_refl))].
 - eapply(Compound.app J sub b lifted w (rn f s));[exact md|exact ih| | | | |exact img|exact xx'|exact yy'].
   + eapply right_equality;[exact(F 0)|apply ArithmeticBinaryConstructors.first_bound].
   + eapply right_equality;[exact(F 0)|apply ArithmeticBinaryConstructors.second_bound].
   + exact(Nodes.move _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(eq_reflexivity _ _)peak peak(rec 0 _ _ eq_refl)).
   + rec_peak peak rec 1.
Qed.
Lemma advance sub (lifted:raised_images sub) G e s b (M:derives G(subst_formula e(needed Var)))(I:derives G(past(both 7(schema sub))e s)):
 derives G(instance 7(schema sub)b e s Var).
Proof. rewrite matrix;unfold needed in M;rewrite ready_sub in M;do 5 apply imp_intro;eapply step;
 [exact lifted|do 5 apply under;exact M|do 5 apply under;exact I|do 4 apply under;apply here|do 3 apply under;apply here|
 do 2 apply under;apply here|apply under,here|apply here]. Qed.
Theorem run G sub b (lifted:raised_images sub) V D W R k s h x j u v t y
 (M:derives G(ready V D W R k))(C:derives G(cap V D s h x k))(E:derives G(eligible b x k))
 (U:derives G(images sub V D W k u v))(X:derives G(action sub W R j u s t))(Y:derives G(action sub W R j v h y)):
 derives G(cap V D t y(limit b W k)k).
Proof.
 pose(e:=fun i=>nth i[V;D;W;R;k]Zero).
 pose proof(BoundedWalk.all 7(schema sub)(needed Var)(OperationRows.small sub)(advance sub lifted) G e
  ltac:(unfold needed;rewrite ready_sub;exact M))as A.
 pose proof(all_elim _ _ s A)as at_s;rewrite prop_inst in at_s.
 pose proof(BoundedWalk.read G 7(schema sub)b e s(fun i=>nth i[h;x;j;u;v;t;y]Zero)at_s
  (bounds G sub e _ _ _ _ _ _ _ _ M C U X Y))as H;rewrite matrix in H.
 exact(imp_elim _ _ _(imp_elim _ _ _(imp_elim _ _ _(imp_elim _ _ _(imp_elim _ _ _ H C) E) U) X) Y).
Qed.
