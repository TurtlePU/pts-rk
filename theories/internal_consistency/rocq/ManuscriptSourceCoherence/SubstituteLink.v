(** Reuse the operand for an application. At either binder obtain the
    translated replacement, its genuine Shift and its Code guard. *)
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptSourceCoherence Require Import UntaggedFunction LiftReplacement SubstituteState.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors ArithmeticInductionSyntax.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation link:=ArithmeticSubstitutionBinaryConstructors.link.
Local Lemma ident t:rn(fun i=>i)t=t.
Proof. induction t;cbn;congruence. Qed.
Theorem obtain G e q u w v Z (F:derives G(models e))(U:derives G(SubstituteState.tag e u v))(C:derives G(code e v))
 (L:derives G(link q(e 2)(Succ(e 1))u w))
 (go:forall J f w',mv G J f->derives J(SubstituteState.tag(act f e)(rn f w)w')->derives J(code(act f e)w')->
 derives J(link q(rn f(e 7))(Succ(rn f(e 6)))(rn f v)w')->derives J(rename_formula f Z)):derives G Z.
Proof.
 destruct q.
 1,2:eapply(LiftReplacement.shifted G (e 1)(e 2)(e 3)(e 4)(e 5)(e 6)(e 7)Zero u w v Z);
  [get_field F|get_field F|get_field F|get_field F|get_field F|get_field F|get_field F|exact L|exact U|
   intros J f w' m t s c;apply(go _ _ _ m (and_left _ _ _ t)c);exact s].
 assert(m:mv G G(fun i=>i))by(intros A h;rewrite ArithmeticInductionSyntax.rename_identity;exact h).
 pose proof(go G (fun i=>i)v m)as h;unfold SubstituteState.tag,code,act in h;rewrite !ident,ArithmeticInductionSyntax.rename_identity in h.
 apply h;[eapply same_input;[exact L|exact U]|exact C|apply eq_reflexivity].
Qed.
Print Assumptions obtain.
