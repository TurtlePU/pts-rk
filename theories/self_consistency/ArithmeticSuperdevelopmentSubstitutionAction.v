(** A genuine edge of the nondeterministic parallel graph commutes with a
    varying argument edge in one step. All hidden images and shifts are
    constructed in the fixed finite worlds of the action. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionCases ArithmeticSuperdevelopmentSubstitutionRules ArithmeticSuperdevelopmentSubstitutionActionSyntax ArithmeticSuperdevelopmentSubstitutionActionModels ArithmeticSuperdevelopmentSubstitutionActionNodes ArithmeticSuperdevelopmentSubstitutionActionBeta ArithmeticSuperdevelopmentSubstitutionIdentity.
Module ArithmeticSuperdevelopmentSubstitutionAction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionCases.ArithmeticSuperdevelopmentSubstitutionCases ArithmeticSuperdevelopmentSubstitutionRules.ArithmeticSuperdevelopmentSubstitutionRules ArithmeticSuperdevelopmentSubstitutionActionSyntax.ArithmeticSuperdevelopmentSubstitutionActionSyntax ArithmeticSuperdevelopmentSubstitutionActionModels.ArithmeticSuperdevelopmentSubstitutionActionModels.
Definition rules G p (F:settings G p):algebra G claim p.
Proof.
 intros K g mv q ep k s bound O E IH;pose proof (lift G p K g mv q ep F) as ff.
 destruct k;[exact (ArithmeticSuperdevelopmentSubstitutionIdentity.identity K q (s 0) (s 1) ff)| | | |].
 destruct IH as [l r];exact (ArithmeticSuperdevelopmentSubstitutionActionNodes.nodes K q PiNode (s 0) (s 1) (s 2) (s 3) (s 4) ff l r).
 destruct IH as [l r];exact (ArithmeticSuperdevelopmentSubstitutionActionNodes.nodes K q LamNode (s 0) (s 1) (s 2) (s 3) (s 4) ff l r).
 destruct IH as [l r];exact (ArithmeticSuperdevelopmentSubstitutionActionNodes.nodes K q AppNode (s 0) (s 1) (s 2) (s 3) (s 4) ff l r).
 destruct E as [l [r b]],IH as [a u];exact (ArithmeticSuperdevelopmentSubstitutionActionBeta.complete K q (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) ff l r b a u).
Defined.
Theorem action G p m t u (F:settings G p) (O:derives G (observed p m t u)):derives G (row p m t u).
Proof. exact (ArithmeticSuperdevelopmentSubstitutionRules.induction G claim p (source_graph G p F) (rules G p F) m t u O). Qed.
Theorem substitute G p m t u n k x y a b (F:settings G p) (O:derives G (observed p m t u)) (H:derives G (inputs p m t u n k x y a b)):derives G (target p n a b).
Proof. exact (use G p m t u n k x y a b (seed_room F) (action G p m t u F O) H). Qed.
End ArithmeticSuperdevelopmentSubstitutionAction.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionAction.action.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionAction.substitute.
