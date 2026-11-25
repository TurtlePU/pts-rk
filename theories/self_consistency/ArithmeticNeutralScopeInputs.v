(** The scope premises for raw substitution interchange follow from the
    smaller original typing rows in the already funded destination checker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticTermTowerBounds ArithmeticFusedZeroBinderPrice ArithmeticScopeCarrier ArithmeticAuxiliaryScope ArithmeticAuxiliaryTypingConstructors ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram ArithmeticProjectedRawInput ArithmeticNeutralDependentSquare
 ArithmeticNeutralCommonSubstitutions ArithmeticTypedSourceParallelEntries.
Module ArithmeticNeutralScopeInputs.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation cap:=ArithmeticScopeCarrier.scope_limit.
Local Abbreviation row:=ArithmeticNeutralCommonSubstitutions.row.
Local Opaque iterate.
Definition source G P Q v (P0:derives G (Le (syntax_bound P) v))(P1:derives G (Le (normal_bound P) v))
 (Q0:derives G (Le (iterate 3413 v)(syntax_bound Q))):derives G (And (Le (syntax_bound P)(syntax_bound Q))(Le (cap (normal_bound P))(syntax_bound Q))).
Proof. apply and_intro.
 - eapply transitive;[exact P0|eapply transitive;[apply increasing|exact Q0]].
 - eapply transitive;[apply (ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticScopeCarrier.scope_limit_subst eq_refl);exact P1|eapply transitive;[apply (height_monotone (height (cap (Var 0))) 3413);vm_compute;lia|exact Q0]].
Qed.
Definition typed_scope G P Q n D t A (M:derives G (conditions P))(N:derives G (conditions Q))
 (B:derives G (And (Le (syntax_bound P)(syntax_bound Q))(Le (cap (normal_bound P))(syntax_bound Q))))(T:derives G (ty P n D t A)):sc G n t.
Proof. exists (syntax_bound Q),(syntax_table Q);split;[exact (original_model _ _ N)|].
 eapply ArithmeticAuxiliaryScope.typing_scope;[eapply and_left;exact B|exact (original_model _ _ M)|exact (original_model _ _ N)|exact (normal_model _ _ M)|exact T|].
 eapply transitive;[apply ArithmeticScopeCarrier.field_limit;[exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Typing [n;D;t;A] 0 T)|exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Typing [n;D;t;A] 2 T)]|eapply and_right;exact B].
Defined.
Definition normal_scope G P Q n t (M:derives G (conditions P))(N:derives G (conditions Q))
 (B:derives G (And (Le (syntax_bound P)(syntax_bound Q))(Le (cap (normal_bound P))(syntax_bound Q))))(T:derives G (nf P n t)):sc G n t.
Proof. exists (syntax_bound Q),(syntax_table Q);split;[exact (original_model _ _ N)|].
 eapply (ArithmeticAuxiliaryScope.normal_scope G true);[eapply and_left;exact B|exact (original_model _ _ M)|exact (original_model _ _ N)|exact (normal_model _ _ M)|exact T|].
 eapply transitive;[apply ArithmeticScopeCarrier.field_limit;[exact (ArithmeticTypedSourceParallelEntries.field _ _ _ _ 0 T)|exact (ArithmeticTypedSourceParallelEntries.field _ _ _ _ 1 T)]|eapply and_right;exact B].
Defined.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Definition collect G P Q v q p D E A C (F:derives G (ArithmeticNeutralDependentSquare.facts P Q v q p))
 (B:derives G (ty P (Succ(Succ(p 0))) E (p 10) C))(T:derives G (ty P (Succ(p 0)) D (p 9) A))(X:derives G (nf P (p 0)(p 1)))
 (i:row G v Substitute [Zero;p 9;p 10;p 2])(s:row G v Shift [Zero;p 1;p 14])(b:row G v Substitute [Succ Zero;p 14;p 10;p 13]):
 ArithmeticNeutralDependentSquare.data G P Q v q p.
Proof.
 pose proof (source G P Q v ltac:(get F) ltac:(get F) ltac:(get F)) as cap0;constructor;[exact F|eapply (typed_scope G P Q);[get F|get F|exact cap0|exact B]|eapply (typed_scope G P Q);[get F|get F|exact cap0|exact T]|eapply (normal_scope G P Q);[get F|get F|exact cap0|exact X]|exact i|exact s|exact b].
Defined.
End ArithmeticNeutralScopeInputs.
Print Assumptions ArithmeticNeutralScopeInputs.collect.
