(** Every constructed table, including the positive context relation,
    fits the common helper-storage allowance. This exposes the bounds
    needed when all model witnesses are quantified in the joint invariant. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticExponentLaws
 ArithmeticProductComparison ArithmeticClauseFormula ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticFiniteSetActions
 ArithmeticPositiveModelTelescope ArithmeticTypingOffsetParameters ArithmeticOffsetContextParameters
 ArithmeticTypingOffsetLimits ArithmeticTypingOffsetLimitActions ArithmeticTypingOffsetModelTelescope
 ArithmeticTypingOffsetModelBudget.
Module ArithmeticTypingOffsetTableBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticTypingOffsetLimits.ArithmeticTypingOffsetLimits
 ArithmeticTypingOffsetLimitActions.ArithmeticTypingOffsetLimitActions
 ArithmeticTypingOffsetModelTelescope.ArithmeticTypingOffsetModelTelescope.
Definition capacity_monotone G B C (H:derives G (Le B C)) :
 derives G (Le (capacity (Succ B)) (capacity (Succ C))).
Proof. unfold capacity;apply ArithmeticExponentLaws.monotone,ArithmeticProductComparison.monotone;
 [apply reflexive|apply ArithmeticSuccessorDeductions.successor_monotone;exact H]. Defined.
Lemma capacity_rename f t : rename_term f (capacity t)=capacity (rename_term f t). Proof. reflexivity. Qed.
Lemma context_storage P : ArithmeticPositiveModelTelescope.storage (ArithmeticPositiveModelTelescope.offset_context P)=capacity (Succ (ArithmeticOffsetContextParameters.context_bound P)). Proof. reflexivity. Qed.
Lemma order_rename f a b : rename_formula f (Le a b)=Le (rename_term f a) (rename_term f b). Proof. reflexivity. Qed.
Definition table_bound G C R N d W F j (HJ:j<24)
 (HT:derives G (tables C R N d W F)) :
 derives G (Le (Var (23-j)) (ArithmeticTypingOffsetModelBudget.storage (up 24 C) (up 24 d) (up 24 W) (up 24 F))).
Proof.
 destruct j as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|j]]]]]]]]]]]]]]]]]]]]]]]];try lia.
 - pose proof HT as H;unfold tables,requests in H;apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   change (derives G (Le (Var 23) (rename_term (fun i=>23+S i) (capacity (Succ (up 0 (scope C d W F))))))) in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 1 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   change (derives G (Le (Var 22) (rename_term (fun i=>22+S i) (capacity (Succ (up 1 (standard_source C d W F))))))) in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 2 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   change (derives G (Le (Var 21) (rename_term (fun i=>21+S i) (capacity (Succ (up 2 (standard_source C d W F))))))) in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 3 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   change (derives G (Le (Var 20) (rename_term (fun i=>20+S i) (capacity (Succ (up 3 (old_path C d W F))))))) in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 4 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   change (derives G (Le (Var 19) (rename_term (fun i=>19+S i) (capacity (Succ (up 4 (old_path C d W F))))))) in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 5 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   change (derives G (Le (Var 18) (rename_term (fun i=>18+S i) (capacity (Succ (up 5 (input C d W F))))))) in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 6 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   change (derives G (Le (Var 17) (rename_term (fun i=>17+S i) (capacity (Succ (up 6 (input C d W F))))))) in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 7 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   change (derives G (Le (Var 16) (rename_term (fun i=>16+S i) (capacity (Succ (up 7 (offset C d W F))))))) in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 8 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   change (derives G (Le (Var 15) (rename_term (fun i=>15+S i) (capacity (Succ (up 8 (offset C d W F))))))) in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 9 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   change (derives G (Le (Var 14) (rename_term (fun i=>14+S i) (capacity (Succ (up 9 (raw C d W F))))))) in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 10 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   change (derives G (Le (Var 13) (rename_term (fun i=>13+S i) (capacity (Succ (up 10 (compact_offset C d W F))))))) in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 11 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   change (derives G (Le (Var 12) (rename_term (fun i=>12+S i) (capacity (Succ (up 11 (compact_offset C d W F))))))) in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 12 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   change (derives G (Le (Var 11) (rename_term (fun i=>11+S i) (capacity (Succ (up 12 (compact_shift C d W F))))))) in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 13 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   change (derives G (Le (Var 10) (rename_term (fun i=>10+S i) (capacity (Succ (up 13 (compact_scope C d W F))))))) in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 14 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   change (derives G (Le (Var 9) (rename_term (fun i=>9+S i) (capacity (Succ (up 14 (compact C d W F))))))) in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 15 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   change (derives G (Le (Var 8) (rename_term (fun i=>8+S i) (capacity (Succ (up 15 (substitution_scope C d W F))))))) in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 16 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   change (derives G (Le (Var 7) (rename_term (fun i=>7+S i) (capacity (Succ (up 16 (substitution_shift C d W F))))))) in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 17 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   change (derives G (Le (Var 6) (rename_term (fun i=>6+S i) (capacity (Succ (up 17 (substitution_target C d W F))))))) in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 18 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   change (derives G (Le (Var 5) (rename_term (fun i=>5+S i) (capacity (Succ (up 18 (weak_aux C d W F))))))) in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 19 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   change (derives G (Le (Var 4) (rename_term (fun i=>4+S i) (capacity (Succ (up 19 (new_path C d W F))))))) in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 20 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   change (derives G (Le (Var 3) (rename_term (fun i=>3+S i) (capacity (Succ (up 20 (new_path C d W F))))))) in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 21 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   change (derives G (Le (Var 2) (rename_term (fun i=>2+S i) (capacity (Succ (up 21 (output C d W F))))))) in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 22 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   change (derives G (Le (Var 1) (rename_term (fun i=>1+S i) (capacity (Succ (up 22 (output_aux C d W F))))))) in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 23 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   rewrite context_storage,context_instance_bound in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply capacity_monotone];unfold model_limit;sum_cover.
Defined.
End ArithmeticTypingOffsetTableBounds.
Print Assumptions ArithmeticTypingOffsetTableBounds.table_bound.
