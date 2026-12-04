(** Open the translations of both binary endpoints before specializing
    the recursive substitution deductions to their physical children. *)
From Stdlib Require Import List.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptSourceCoherence Require Import UntaggedNodes UntaggedView SubstituteState.
From ManuscriptArithmeticPass Require Import DegreeProgram RawViews.
From ManuscriptArithmeticTyping Require TypingProgram.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticDomainSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Definition node q:=Untagged.target(mode_shape q).
Lemma node_ren q x y f:rn f(node q x y)=node q(rn f x)(rn f y).
Proof. destruct q;unfold node,Untagged.target,mode_shape,form,TypingProgram.prod,TypingProgram.ap,TypingProgram.sort;
 repeat rewrite binary_rename;reflexivity. Qed.
Theorem open_nodes G e q l r l' r' x y Z (F:derives G(models e))
 (B:derives G(SubstituteState.tag e(binary(ArithmeticBinaryConstructors.tag q)l r)x))
 (Y:derives G(SubstituteState.tag e(binary(ArithmeticBinaryConstructors.tag q)l' r')y))
 (use:forall J f a b c d,mv G J f->
 derives J(SubstituteState.tag(act f e)(rn f l)a)->derives J(SubstituteState.tag(act f e)(rn f r)b)->
 derives J(SubstituteState.tag(act f e)(rn f l')c)->derives J(SubstituteState.tag(act f e)(rn f r')d)->
 derives J(Eq(node q a b)(rn f x))->derives J(Eq(node q c d)(rn f y))->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 assert(M:derives G(Untagged.table(UntaggedRows.width(e 1))(e 3)))by(get_field F).
 eapply(binary_node _ _ _ q _ _ _ _ M B);intros I f a b m L R X.
 pose proof(m _ F)as F';rewrite models_ren in F'.
 pose proof(m _ Y)as Y';rewrite tag_ren,binary_rename in Y'.
 eapply(binary_node I (UntaggedRows.width(act f e 1))(act f e 3)q _ _ _ _ ltac:(get_field F') Y');intros J g c d n L' R' T.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use _ _ (rn g a)(rn g b)c d).
 - intros A D;pose proof(n _ (m _ D))as h;rewrite ArithmeticDomainSyntax.rename_formula_comp in h;exact h.
 - pose proof(n _ L)as h;rewrite row_ren,!rename_term_comp,width_ren in h;exact h.
 - pose proof(n _ R)as h;rewrite row_ren,!rename_term_comp,width_ren in h;exact h.
 - unfold act in L';rewrite width_ren,!rename_term_comp in L';exact L'.
 - unfold act in R';rewrite width_ren,!rename_term_comp in R';exact R'.
 - change(derives I(Eq(node q a b)(rn f x)))in X;pose proof(n _ X)as h;
   cbn [rename_formula] in h;rewrite node_ren,rename_term_comp in h;exact h.
 - rewrite rename_term_comp in T;exact T.
Qed.
Print Assumptions open_nodes.
