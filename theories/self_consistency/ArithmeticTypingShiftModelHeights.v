(** Concrete heights for the acyclic typing-transport bounds. Each prior
    component is reused by its proved height, avoiding expanded-tree evaluation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticTermTowerBounds ArithmeticCallTowerHeights ArithmeticTypingShiftModelLimits ArithmeticReadbackScopeBounds ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticContextInsertionBounds ArithmeticTypingShiftSetup ArithmeticSubstitutionTransportCarrier ArithmeticSerializationBounds ArithmeticLookupShiftSetup ArithmeticReadbackShiftSetup ArithmeticNormalCallBounds ArithmeticNormalizedProgram.
Module ArithmeticTypingShiftModelHeights.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticCallTowerHeights.ArithmeticCallTowerHeights ArithmeticTypingShiftModelLimits.ArithmeticTypingShiftModelLimits.
Lemma scope_height : height (scope_limit (Var 0))=56.
Proof. unfold scope_limit,ArithmeticReadbackScopeBounds.limit.
 repeat first [rewrite call_height|rewrite level_height|rewrite ambient_height|progress cbn [height map fold_right]].
 reflexivity. Qed.
Local Opaque scope_limit.
Lemma replacement_height : height (replacement_limit (Var 0))=85.
Proof. unfold replacement_limit,ArithmeticScopeCarrier.scope_limit.
 repeat first [rewrite scope_height|rewrite call_height|rewrite level_height|rewrite ambient_height|progress cbn [height map fold_right]].
 reflexivity. Qed.
Local Opaque replacement_limit.
Lemma lookup_height : height (lookup_limit (Var 0))=112.
Proof. unfold lookup_limit,ArithmeticScopeCarrier.scope_limit.
 repeat first [rewrite scope_height|rewrite replacement_height|rewrite call_height|rewrite level_height|rewrite ambient_height|progress cbn [height map fold_right]].
 reflexivity. Qed.
Local Opaque lookup_limit.
Lemma shift_height : height (shift_limit (Var 0))=132.
Proof. unfold shift_limit,ArithmeticShiftEnvelopes.limit,ArithmeticShiftEnvelopes.exponent.
 repeat first [rewrite scope_height|rewrite replacement_height|rewrite lookup_height|rewrite call_height|rewrite level_height|rewrite ambient_height|progress cbn [height map fold_right]].
 reflexivity. Qed.
Local Opaque shift_limit.
Lemma context_height : height (context_limit (Var 0))=134.
Proof. unfold context_limit,ArithmeticContextInsertionBounds.limit,ArithmeticContextInsertionBounds.exponent,ArithmeticShiftEnvelopes.exponent.
 repeat first [rewrite scope_height|rewrite replacement_height|rewrite lookup_height|rewrite shift_height|rewrite call_height|rewrite level_height|rewrite ambient_height|progress cbn [height map fold_right]].
 reflexivity. Qed.
Local Opaque context_limit.
Lemma output_height : height (output_limit (Var 0))=181.
Proof. unfold output_limit,ArithmeticTypingShiftSetup.original_limit,ArithmeticSubstitutionTransportCarrier.limit,ArithmeticLookupShiftSetup.target_limit,ArithmeticSerializationBounds.limit,ArithmeticSerializationBounds.exponent.
 repeat first [rewrite scope_height|rewrite replacement_height|rewrite lookup_height|rewrite shift_height|rewrite context_height|rewrite call_height|rewrite level_height|rewrite ambient_height|progress cbn [height map fold_right]].
 reflexivity. Qed.
Local Opaque output_limit.
Lemma typing_height : height (typing_limit (Var 0))=185.
Proof. unfold typing_limit,ArithmeticTypingShiftSetup.auxiliary_limit,ArithmeticReadbackShiftSetup.auxiliary_limit,ArithmeticNormalCallBounds.both_head,ArithmeticNormalizedProgram.query.
 repeat first [rewrite scope_height|rewrite replacement_height|rewrite lookup_height|rewrite shift_height|rewrite context_height|rewrite output_height|rewrite call_height|rewrite level_height|rewrite ambient_height|progress cbn [height map fold_right]].
 reflexivity. Qed.
Local Opaque typing_limit.
Lemma model_height : height (model_limit (Var 0))=197.
Proof. unfold model_limit;cbn [height];rewrite scope_height,replacement_height,lookup_height,shift_height,context_height,output_height,typing_height;reflexivity. Qed.
End ArithmeticTypingShiftModelHeights.
Print Assumptions ArithmeticTypingShiftModelHeights.model_height.
