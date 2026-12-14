(** A formal reflexive body edge acts on two different actual substituents.
    Scope, typed node count and sort support of the arguments are inherited
    through the same binder congruence as for each nonreflexive body edge. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticParallelPassShapes ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionActionSyntax ArithmeticSuperdevelopmentSubstitutionActionModels ArithmeticSuperdevelopmentSubstitutionActionNodes ArithmeticSuperdevelopmentSubstitutionIdentityInduction ArithmeticSuperdevelopmentSubstitutionIdentityRow ArithmeticSuperdevelopmentSubstitutionIdentityLeaves.
Module ArithmeticSuperdevelopmentSubstitutionIdentity.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionActionSyntax.ArithmeticSuperdevelopmentSubstitutionActionSyntax ArithmeticSuperdevelopmentSubstitutionActionModels.ArithmeticSuperdevelopmentSubstitutionActionModels.
Theorem identity G p m t (F:settings G p):derives G (row p m t t).
Proof.
 eapply ArithmeticSuperdevelopmentSubstitutionIdentityRow.from_cases;[exact (scope_model G p F)|exact (seed_room F)|].
 intros K f mv q eq s n a b ch;pose proof (lift G p K f mv q eq F) as ff.
 destruct s as [var|o].
 - exact (ArithmeticSuperdevelopmentSubstitutionIdentityLeaves.row K q n var a ff).
 - destruct ch as [L R];eapply ArithmeticSuperdevelopmentSubstitutionActionNodes.nodes;[exact ff|exact L|exact R].
Qed.
End ArithmeticSuperdevelopmentSubstitutionIdentity.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionIdentity.identity.
