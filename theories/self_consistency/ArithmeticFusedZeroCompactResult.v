(** Recover both actual zero-rank replacements in the current local worker.
    The paid terminal model remains a proof device; destination typing,
    normality and head-change witnesses are retained verbatim. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax ArithmeticTypingScopes
 ArithmeticFusedZeroBinderBudget ArithmeticFusedZeroReentry ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameBounds
 ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameActions ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedZeroCompactResult.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameBounds.ArithmeticFusedZeroFrameBounds
 ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves.
Definition compact F v k C t A:=ArithmeticTypedReplacementSyntax.result (classes F) (destination F) (width F)
 (worker_bound (worker v)) (worker_table (worker v)) Zero k C (v 12) (v 13) (v 14) t A.
Lemma compact_ren F v k C t A f:rename_formula f (compact F v k C t A)=compact (rename_family f F)
 (fun i=>rename_term f (v i)) (rename_term f k) (rename_term f C) (rename_term f t) (rename_term f A).
Proof. unfold compact;rewrite ArithmeticTypedReplacementSyntax.result_rename,ArithmeticFusedZeroFrameActions.width_ren;reflexivity. Qed.
Section Point.
Context (G:list formula) (F:family) (v:nat->term) (k C t A:term) (M:ready G F)
 (Z:derives G (state F v k C))
 (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing (origin F) k C t A))
 (NB:derives G (Le (normal_bound (origin F)) (entry_size F))).
Let N:=terminal F.
Let K:=worker v.
Let COV:=terminal_cover G F v k C M Z.
Let ENV:=terminal_environment G F v k C Z (M terminal_model) COV.
Let SCOPE:=ArithmeticTypingScopes.typing_scopes G _ _ _ _ _ _ _ _ k C t A
 (M old_scope) (M old_normal) (original_model _ _ (M origin_model)) (original_model _ _ (M terminal_model))
 (normal_model _ _ (M origin_model)) (normal_model _ _ (M terminal_model)) TY.
Definition field_entry j:derives G (Le (nth j [k;C;t;A] Zero) (entry_size F)).
Proof. eapply transitive;[apply ArithmeticDiscreteOrder.reflects;
 exact (ArithmeticCheckerFacts.field_bound G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;C;t;A] j TY)|exact NB]. Defined.
Definition replacement body value (BT:derives G (Le body (entry_size F)))
 (SC:derives G (ArithmeticCheckerFacts.fact (syntax_table N) (Succ (syntax_bound N)) ArithmeticCheckerProgram.Scope [k;body]))
 (PR:derives G (ArithmeticTypedEnvironmentSyntax.replaced N Zero (v 12) (v 14) body value)):
 derives G (ArithmeticTypedEnvironmentSyntax.replaced K Zero (v 12) (v 14) body value).
Proof.
 eapply (ArithmeticFusedZeroBinderBudget.domain G N K (entry_size F) (depth F) (v 8) (v 12) k (v 14) body value);
 [exact (M terminal_model)|exact (local_conditions G F v k C Z)|exact COV|exact (profile G F v k C Z)|
 exact (within G F v k C Z)|exact BT| |exact (and_left _ _ _ ENV)|exact (and_right _ _ _ ENV)|exact SC|exact PR].
 eapply and_left;do 3 eapply and_right;exact Z.
Defined.
Definition point u V
 (P:derives G (ArithmeticTypedReplacementSyntax.point (classes F) (destination F) (worker_bound N) (worker_table N)
 Zero k C (v 12) (v 13) (v 14) t A u V)):
 derives G (ArithmeticTypedReplacementSyntax.point (classes F) (destination F) (worker_bound K) (worker_table K)
 Zero k C (v 12) (v 13) (v 14) t A u V).
Proof.
 apply and_intro.
 - exact (replacement t u (field_entry 2) (and_left _ _ _ (and_right _ _ _ SCOPE)) (and_left _ _ _ P)).
 - apply and_intro.
   + exact (replacement A V (field_entry 3) (and_right _ _ _ (and_right _ _ _ SCOPE)) (and_left _ _ _ (and_right _ _ _ P))).
   + do 2 eapply and_right;exact P.
Defined.
End Point.
Definition recover G F v k C t A (M:ready G F) (Z:derives G (state F v k C))
 (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing (origin F) k C t A))
 (NB:derives G (Le (normal_bound (origin F)) (entry_size F)))
 (R:derives G (result F k C t A (v 12) (v 13) (v 14))):derives G (compact F v k C t A).
Proof.
 unfold compact,result in *;eapply ArithmeticBoundedBlockMapping.map_block;[|exact R].
 match goal with |-derives (?I::?J) _=>pose (K:=I::J);pose (g:=fun i=>2+i);
 pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 2 (width F) G I) end.
 pose proof (mv _ Z) as ZZ;rewrite ArithmeticFusedZeroFrameActions.state_ren in ZZ.
 pose proof (mv _ TY) as TT;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in TT.
 pose proof (mv _ NB) as BB;cbn [rename_formula] in BB.
 exact (point K (up_family 2 F) (fun i=>up 2 (v i)) (up 2 k) (up 2 C) (up 2 t) (up 2 A)
 (ArithmeticFusedZeroFrameWitnesses.ready_at G K g mv F M) ZZ TT BB (Var 1) (Var 0) (here _ _)).
Defined.
End ArithmeticFusedZeroCompactResult.
Print Assumptions ArithmeticFusedZeroCompactResult.replacement.
Print Assumptions ArithmeticFusedZeroCompactResult.recover.
