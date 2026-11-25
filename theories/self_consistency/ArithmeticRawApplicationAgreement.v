(** A substitution in an application has the same two children as the
    substitutions independently observed for its function and argument. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticSourceModelWitnesses
 ArithmeticSubstitutionNodeView ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticParallelPassEffect ArithmeticFactTransport.
Module ArithmeticRawApplicationAgreement.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation sub:=ArithmeticParallelPassViewSyntax.contracted.
Local Abbreviation rn:=rename_term.
Definition at_node G p q s x f a y d e v F A (P:derives G (frame p)) (Q:derives G (frame q)) (S0:derives G (frame s))
 (N:derives G (ArithmeticSubstitutionNodeView.point AppNode (p 1)(Succ(p 2)) Zero x f a y d e v))
 (SF:derives G (sub q f x F)) (SA:derives G (sub s a x A)):derives G (Eq y (binary TApp F A)).
Proof.
 assert (E:derives G (Eq x v)) by (eapply and_left;eapply and_right;exact N).
 assert (raw:derives G (sub p a x e)).
 { eapply ArithmeticFactTransport.transport;[|do 3 eapply and_right;exact N];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;exact E]. }
 eapply transitivity;[eapply and_left;exact N|apply binary_equal].
 - eapply ArithmeticParallelPassEffect.substitution;[exact P|exact Q|eapply and_left;do 2 eapply and_right;exact N|exact SF].
 - exact (ArithmeticParallelPassEffect.substitution _ _ _ _ _ _ _ P S0 raw SA).
Qed.
Theorem application G p q s x f a y F A (P:derives G (frame p)) (Q:derives G (frame q)) (S0:derives G (frame s))
 (H:derives G (sub p (binary TApp f a) x y)) (SF:derives G (sub q f x F)) (SA:derives G (sub s a x A)):
 derives G (Eq y (binary TApp F A)).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (ArithmeticSubstitutionNodeView.node_view _ AppNode _ _ _ _ _ _ _ (and_left _ _ _ P) H)].
 unfold ArithmeticQuantifierBlocks.raise;cbn [rename_formula];rewrite binary_rename.
 match goal with |-derives (?V::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 3 G (p 2) V) end.
 set (g:=fun i=>3+i).
 eapply (at_node _ (ren g p)(ren g q)(ren g s)(rn g x)(rn g f)(rn g a)(rn g y)(Var 2)(Var 1)(Var 0));
 [pose proof (m _ P) as h;rewrite frame_rename in h;exact h|pose proof (m _ Q) as h;rewrite frame_rename in h;exact h|pose proof (m _ S0) as h;rewrite frame_rename in h;exact h|apply here|
 pose proof (m _ SF) as h;rewrite ArithmeticParallelPassViewSyntax.contracted_rename in h;exact h|
 pose proof (m _ SA) as h;rewrite ArithmeticParallelPassViewSyntax.contracted_rename in h;exact h].
Qed.
End ArithmeticRawApplicationAgreement.
Print Assumptions ArithmeticRawApplicationAgreement.application.
