(** Supply the next binder with the literal head bound as well as lookup
    recovery. All grades share a reserve in the same observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax
 ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionCancellation ArithmeticParallelPassBudget ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetInsertion
 ArithmeticFusedFutureAnchor ArithmeticFusedContextRecovery ArithmeticContextLookupModelSyntax
 ArithmeticFusedLookupRecovery ArithmeticFusedBinderLookup
 ArithmeticFusedBinderAllowance.
Module ArithmeticFusedGradedLookup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Module Q := ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module A := ArithmeticFusedBinderAllowance.ArithmeticFusedBinderAllowance.
Local Abbreviation floor := ArithmeticFusedFutureAnchor.floor.
Local Abbreviation ctx B R n X := (fact R (Succ B) Context [n;X]).
Local Abbreviation low P n X := (ctx (Q.scope_bound P) (Q.scope_table P) n X).
Local Abbreviation high P n X := (ctx (Q.out_bound P) (Q.out_original P) n X).
Local Abbreviation valid := ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation ext := (binary StructuralCodes.GExtend).
Definition room P seed h := Le (floor (A.cap seed h)) (Q.scope_bound P).
Definition state P seed g n X := And (A.head seed g n X) (ArithmeticFusedLookupRecovery.result P n X).

Lemma state_ren P seed g n X f : rename_formula f (state P seed g n X) =
 state (Q.rename_parameters f P) (rename_term f seed) (rename_term f g) (rename_term f n) (rename_term f X).
Proof. unfold state; cbn [rename_formula]; rewrite A.head_ren,ArithmeticFusedLookupRecovery.result_ren;reflexivity. Qed.
Lemma state_sub P seed g n X f : subst_formula f (state P seed g n X) =
 state (Q.subst_parameters f P) (subst_term f seed) (subst_term f g) (subst_term f n) (subst_term f X).
Proof. unfold state; cbn [subst_formula]; rewrite A.head_sub,ArithmeticFusedLookupRecovery.result_sub;reflexivity. Qed.
Lemma state_bounded P seed g n X : bounded (state P seed g n X).
Proof. apply bounded_and; [constructor|apply ArithmeticFusedLookupRecovery.result_bounded]. Qed.

Definition floor_monotone G x y (H:derives G (Le x y)) : derives G (Le (floor x) (floor y)).
Proof.
 pose proof (ArithmeticParallelPassBudget.expression_monotone (floor (Var 0)) G
   (fun _=>x) (fun _=>y) (fun _=>H)) as p.
 cbn [floor subst_term] in p.
 rewrite !ArithmeticFusedContextRecovery.capacity_subst,!ArithmeticContextLookupModelSyntax.completion_limit_subst,
   !ArithmeticFusedContextRecovery.capacity_subst in p;exact p.
Defined.
Definition room_at G P seed g h (bound:derives G (Le g h)) (fund:derives G (room P seed h)) :
 derives G (room P seed g).
Proof. eapply transitive; [apply floor_monotone,A.cap_monotone;exact bound|exact fund]. Defined.

Definition parent_input G P seed g n X (m:derives G (valid P))
 (fund:derives G (room P seed g)) (p:derives G (state P seed g n X)) :
 derives G (ArithmeticFusedLookupRecovery.input P (A.cap seed g) n X).
Proof.
 apply and_intro; [|apply and_intro;[apply A.head_bound;exact (and_left _ _ _ p)|exact fund]].
 eapply ArithmeticModelCarrier.original_fact; [apply ArithmeticTypingOffsetInsertion.scope_target;exact m|
   apply ArithmeticTypingOffsetModels.scope_original;exact m|
   apply ArithmeticTypingOffsetModels.target_original;exact m|].
 exact (and_left _ _ _ (and_right _ _ _ p)).
Defined.
Definition enter G P seed n X (m:derives G (valid P)) (fund:derives G (room P seed Zero))
 (c:derives G (high P n X)) (init:derives G (Le (invoke Context [n;X]) seed)) :
 derives G (state P seed Zero n X).
Proof.
 pose proof (A.start _ _ _ _ init) as b.
 apply and_intro; [exact b|eapply ArithmeticFusedLookupRecovery.construct;[exact m|]].
 apply and_intro; [exact c|apply and_intro;[exact (A.head_bound _ _ _ _ _ b)|exact fund]].
Defined.

Definition extend G P seed g n X V (m:derives G (valid P)) (fund:derives G (room P seed g))
 (p:derives G (state P seed g n X)) (v:derives G (Le V seed))
 (sc:derives G (fact (Q.scope_table P) (Succ (Q.scope_bound P)) Scope [n;V])) :
 derives G (state P seed (Succ g) (Succ n) (ext X V)).
Proof.
 apply and_intro; [exact (A.extend _ _ _ _ _ _ (and_left _ _ _ p) v)|].
 eapply ArithmeticFusedBinderLookup.extension; [exact m|exact (parent_input _ _ _ _ _ _ m fund p)|exact sc|].
 eapply transitive; [apply ArithmeticAdditionCancellation.extend_right|exact (A.seed_envelope _ _ g _ v)].
Defined.
End ArithmeticFusedGradedLookup.
Print Assumptions ArithmeticFusedGradedLookup.enter.
Print Assumptions ArithmeticFusedGradedLookup.extend.
