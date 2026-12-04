(** Genuine substitution under either side of each binary constructor.
    Unchanged sides agree by original Substitute functionality. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticSubstitutionFunctionality ArithmeticSourceModelWitnesses
 ArithmeticCallArguments ArithmeticSuccessorDeductions.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptObservationCost Require Payment.
From ManuscriptSignedSubstitution Require Export Logical Halves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term. Local Abbreviation act:=RoundLogic.mapped.
Definition node p:=match p with EquationProgram.pi=>PiNode|EquationProgram.lambda=>LamNode|EquationProgram.app=>AppNode end.
Lemma tag_eq p:tag(node p)=EquationProgram.parent_tag p. Proof. destruct p;reflexivity. Qed.
Lemma next_eq p n:next(node p)n=EquationProgram.inside p n. Proof. destruct p;reflexivity. Qed.
Lemma under_eq G p N n(E:derives G(Eq N(Succ n))):derives G(Eq(EquationProgram.inside p N)(Succ(EquationProgram.inside p n))).
Proof. destruct p;first[apply successor,E|exact E]. Qed.
Local Ltac fields P link first second:=pose(link:=and_left _ _ _(and_right _ _ _ P));
 pose(first:=and_left _ _ _(and_right _ _ _(and_right _ _ _ P)));pose(second:=and_right _ _ _(and_right _ _ _(and_right _ _ _ P))).
Local Ltac room A F l r s t:=intros [|[|[|[|[|j]]]]];first[exact(depth_in _ _ _ _ _ F A)|apply zero|
 exact(Payment.within _ _ _ _ _ 3 l)|exact(Payment.within _ _ _ _ _ 3 r)|exact(Payment.within _ _ _ _ _ 3 s)|
 exact(Payment.within _ _ _ _ _ 3 t)|destruct j;apply zero].
Lemma left_at G e p a n k z x y l r s t u(D:data G e(EquationProgram.left p)a)(E:derives G(Eq(a 0)(Succ n)))
 (A:derives G(active e n k z))(P:derives G(parts e(node p)k z(a 2)(a 4)x l r u))
 (Q:derives G(parts e(node p)k z(a 3)(a 4)y s t u)):
 derives G(answer e false n(component(EquationProgram.left p)a 1)x y).
Proof.
 pose(F:=funded D);fields P link ll lr;fields Q other rl rr.
 pose(asub:=enter _ _ _ _ _ _ _ F(old_depth _ _ _ _ _ D E)A link).
 pose(eq:=ArithmeticSubstitutionFunctionality.substitution_unique _ _ _ _ _ _ _ _(get _ _ cuts F)lr rr).
 pose(child:=recursive _ _ _ _ 0 _ _ _ _ _ _ D eq_refl E A ll rl).
 pose(so:=Scopes.move _ _ _ _ (get _ _ old F)(and_left _ _ _(syntax D))).
 pose(si:=depth_eq _ _ _ _ _ _(under_eq _ p _ _ E)so).
 rewrite !next_eq in asub. pose proof lr as lr';change(derives G(cut e(next(node p)k)u(a 4)r))in lr';rewrite next_eq in lr'.
 pose(scoped:=after _ _ _ _ _ _ _ F asub si lr').
 pose(b:=regs[n;Zero;l;s;r]).
 assert(out:derives G(answer e false n(component(EquationProgram.left p)a 1)
   (binary(EquationProgram.parent_tag p)l r)(binary(EquationProgram.parent_tag p)s r))).
 { apply(Replay.build G e(EquationProgram.left p)a b F(old_key _ _ _ _ D));[room A F ll lr rl rr|sole_child child|exact(and_intro _ _ _ scoped(eq_reflexivity _ _))]. }
 pose(X:=and_left _ _ _ P);pose(Y:=and_left _ _ _ Q);rewrite tag_eq in X,Y.
 eapply endpoints;[exact(symmetry _ _ _ X)| |exact out].
 exact(transitivity _ _ _ _(binary_equal _ _ _ _ _ _(eq_reflexivity _ _)eq)(symmetry _ _ _ Y)).
Qed.
Lemma right_at G e p a n k z x y l r s t u(D:data G e(EquationProgram.right p)a)(E:derives G(Eq(a 0)(Succ n)))
 (A:derives G(active e n k z))(P:derives G(parts e(node p)k z(a 1)(a 3)x l r u))
 (Q:derives G(parts e(node p)k z(a 1)(a 4)y s t u)):
 derives G(answer e false n(component(EquationProgram.right p)a 1)x y).
Proof.
 pose(F:=funded D);fields P link ll lr;fields Q other rl rr.
 pose(asub:=enter _ _ _ _ _ _ _ F(old_depth _ _ _ _ _ D E)A link).
 pose(eq:=ArithmeticSubstitutionFunctionality.substitution_unique _ _ _ _ _ _ _ _(get _ _ cuts F)ll rl).
 rewrite !next_eq in asub.
 pose proof lr as lr';pose proof rr as rr';change(derives G(cut e(next(node p)k)u(a 3)r))in lr';
 change(derives G(cut e(next(node p)k)u(a 4)t))in rr';rewrite next_eq in lr',rr'.
 pose(child:=recursive _ _ _ _ 0 _ _ _ _ _ _ D eq_refl (under_eq _ p _ _ E)asub lr' rr').
 pose(so:=Scopes.move _ _ _ _ (get _ _ old F)(and_left _ _ _(syntax D))).
 pose(scoped:=after _ _ _ _ _ _ _ F A(depth_eq _ _ _ _ _ _ E so)ll).
 pose(b:=regs[n;l;Zero;r;t]).
 assert(out:derives G(answer e false n(component(EquationProgram.right p)a 1)
   (binary(EquationProgram.parent_tag p)l r)(binary(EquationProgram.parent_tag p)l t))).
 { apply(Replay.build G e(EquationProgram.right p)a b F(old_key _ _ _ _ D));[room A F ll lr rl rr|sole_child child|exact(and_intro _ _ _ scoped(eq_reflexivity _ _))]. }
 pose(X:=and_left _ _ _ P);pose(Y:=and_left _ _ _ Q);rewrite tag_eq in X,Y.
 eapply endpoints;[exact(symmetry _ _ _ X)| |exact out].
 exact(transitivity _ _ _ _(binary_equal _ _ _ _ _ _ eq(eq_reflexivity _ _))(symmetry _ _ _ Y)).
Qed.
Local Ltac descend p D F E A L R use:=eapply(Halves.both _ _ (node p) _ _ _ _ _ _ _ _ _ F);
 [rewrite tag_eq;exact L|rewrite tag_eq;exact R|];intros J f m l r s t v H K;rewrite answer_ren,component_ren;
 let A1:=fresh "active" in pose proof(m _ A)as A1;rewrite active_ren in A1;
 exact(use _ _ p _ _ _ _ _ _ _ _ _ _ _(copied _ _ _ _ _ _ m D)(m _ E)A1 H K).
Theorem left_case p:branch(EquationProgram.left p).
Proof. intros G e a n k z x y D E A L R;pose(F:=funded D);descend p D F E A L R left_at. Qed.
Theorem right_case p:branch(EquationProgram.right p).
Proof. intros G e a n k z x y D E A L R;pose(F:=funded D);descend p D F E A L R right_at. Qed.
Print Assumptions right_case.
