(** Substitution at any cutoff preserves the application at its root.
    The two child substitutions may have been computed in different tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticSourceModelWitnesses ArithmeticSubstitutionNodeView ArithmeticSubstitutionModelRecovery ArithmeticFactTransport.
Module ArithmeticApplicationSubstitutionHeads.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term.
Definition raw W R k x t y:=fact R (Succ W) Substitute [k;x;t;y].
Lemma raw_ren W R k x t y g:rename_formula g (raw W R k x t y)=raw (rn g W)(rn g R)(rn g k)(rn g x)(rn g t)(rn g y).
Proof. unfold raw;rewrite fact_rename;reflexivity. Qed.
Definition join G W R V S0 U T k x f a y d e v F A
 (M:derives G (model W R (Succ W))) (N:derives G (model V S0 (Succ V))) (O:derives G (model U T (Succ U)))
 (H:derives G (ArithmeticSubstitutionNodeView.point AppNode R (Succ W) k x f a y d e v))
 (L:derives G (raw V S0 k x f F)) (B:derives G (raw U T k x a A)):derives G (Eq y (binary TApp F A)).
Proof.
 assert (E:derives G (Eq x v)) by (eapply and_left;eapply and_right;exact H).
 assert (K:derives G (raw W R k x a e)).
 { eapply ArithmeticFactTransport.transport;[|do 3 eapply and_right;exact H];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;exact E]. }
 eapply transitivity;[eapply and_left;exact H|apply binary_equal].
 - eapply ArithmeticSubstitutionModelRecovery.cross_unique;[exact M|exact N|eapply and_left;do 2 eapply and_right;exact H|exact L].
 - exact (ArithmeticSubstitutionModelRecovery.cross_unique _ _ _ _ _ _ _ _ _ _ M O K B).
Qed.
Theorem application G W R V S0 U T k x f a y F A
 (M:derives G (model W R (Succ W))) (N:derives G (model V S0 (Succ V))) (O:derives G (model U T (Succ U)))
 (H:derives G (raw W R k x (binary TApp f a) y)) (L:derives G (raw V S0 k x f F)) (B:derives G (raw U T k x a A)):
 derives G (Eq y (binary TApp F A)).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (ArithmeticSubstitutionNodeView.node_view _ AppNode _ _ _ _ _ _ _ M H)].
 unfold ArithmeticQuantifierBlocks.raise;cbn [rename_formula];rewrite binary_rename.
 match goal with |-derives (?H0::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 3 G W H0) end.
 set (g:=fun i=>3+i).
 eapply (join _ (rn g W)(rn g R)(rn g V)(rn g S0)(rn g U)(rn g T)(rn g k)(rn g x)(rn g f)(rn g a)(rn g y)(Var 2)(Var 1)(Var 0)).
 all: first [apply here|let b:=fresh in match goal with _=>first [pose proof (m _ M) as b;rewrite model_rename in b;exact b|
 pose proof (m _ N) as b;rewrite model_rename in b;exact b|pose proof (m _ O) as b;rewrite model_rename in b;exact b|
 pose proof (m _ L) as b;rewrite raw_ren in b;exact b|pose proof (m _ B) as b;rewrite raw_ren in b;exact b] end].
Qed.
End ArithmeticApplicationSubstitutionHeads.
Print Assumptions ArithmeticApplicationSubstitutionHeads.application.
