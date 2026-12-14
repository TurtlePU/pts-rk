From Stdlib Require Import List.
From ManuscriptPositiveRouting Require Import HitTyping Settings Recursion FrameCaps PassCases.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPositiveDescent Require Nodes.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Lemma route G e root n D E q T g A b tag h z x y c
 (M:derives G(models e))(I:derives G(past(both 11 schema)e root))(lt:derives G(Le(Succ q)root))
 (body:derives G(incoming e n D E q b h T g))(P:derives G(pass e(lam A b)(lam tag h)x y c))
 (C:derives G(cap e(lam A b)(lam tag h)z(Succ(e 4))))(Z:derives G(range e z))(pos:derives G(Le(Succ Zero)c)):
 derives G(cap e x y z(e 4)).
Proof.
 eapply(PassCases.lambda _ _ _ _ _ _ _ _ _ _ M P pos);intros J f m t l j next sx sy.
 pose(w:=act f e);pose proof(m _ M)as mm;rewrite models_ren in mm;pose proof(m _ I)as ih;rewrite past_ren in ih.
 pose proof(m _ Z)as zz;rewrite range_ren in zz;pose proof(m _ body)as p;rewrite incoming_ren in p.
 pose proof(m _ C)as cc;rewrite Recursion.cap_ren in cc;unfold lam in cc;rewrite !ArithmeticBinaryConstructors.binary_rename in cc.
 pose(old:=FrameCaps.previous _ _ _ _ _ _ (Settings.ready _ _ mm)(and_right _ _ _(next_range _ _ _ zz))).
 pose(kid:=FrameCaps.body _ _ _ _ _ _ _ _ _ _ _ old(Settings.field _ _ _ _ 1 mm next)(Settings.field _ _ _ _ 2 mm next)cc).
 pose(output:=Recursion.child _ w _ _ _ _ _ _ _ _ _ _ _ _ _ mm ih(m _ lt)p next kid(raw_range _ _ _ zz)).
 pose(aa:=m _ (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticBinaryConstructors.first_bound G TLam A b))
  (Settings.field _ _ _ _ 1 M P))).
 pose(new:=FrameCaps.rebuild _ _ _ _ _ _ _ _ _ _ _ _ _ (Settings.ready _ _ mm)cc output aa
 (Settings.field _ _ _ _ 3 mm next)(Settings.field _ _ _ _ 4 mm next)(and_right _ _ _ zz)).
 rewrite Recursion.cap_ren;exact(Nodes.move _ _ _ _ _ _ _ _ _ _ _ sx sy(eq_reflexivity _ _)(eq_reflexivity _ _)new).
Qed.
