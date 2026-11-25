(** Intermediate insertion exists by original scope recovery and Shift totality. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeViews ArithmeticReadbackShiftSetup ArithmeticReadbackShiftCarrier
 ArithmeticShiftTotality ArithmeticShiftOutputSyntax ArithmeticHeadPathProgram ArithmeticHeadPathShift ArithmeticStandardProgram ArithmeticStandardScopes
 ArithmeticReadbackScopeBounds ArithmeticStandardShiftSetup ArithmeticStandardShiftSyntax.
Module ArithmeticStandardShiftCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticStandardShiftSetup.ArithmeticStandardShiftSetup ArithmeticStandardShiftSyntax.ArithmeticStandardShiftSyntax.
Definition scope_model G P (HM:derives G (conditions P)) : derives G (model (scope_bound P) (scope_table P) (Succ (scope_bound P))).
Proof. exact (ArithmeticReadbackShiftSetup.scope_original G (insertion P) (insertion_conditions G P HM)). Defined.
Definition shift_model G P (HM:derives G (conditions P)) : derives G (model (shift_bound P) (shift_table P) (Succ (shift_bound P))).
Proof. exact (ArithmeticReadbackShiftSetup.insertion_original G (insertion P) (insertion_conditions G P HM)). Defined.
Definition source_scope G P n t j u (HM:derives G (conditions P))
 (HF:derives G (source P n t j u)) (HS:derives G (scope P n u)) : derives G (scope P n t).
Proof.
 pose proof (insertion_conditions G P HM) as H.
 exact (ArithmeticStandardScopes.source_scope G (old_standard_bound P) (old_standard_table P)
 (old_path_bound P) (old_path_table P) (src_bound P) (src_aux P) (src_bound P) (src_original P)
 (scope_bound P) (scope_table P) u n t j
 (ArithmeticReadbackShiftSetup.source_original G (insertion P) H) (scope_model G P HM)
 (ArithmeticReadbackShiftSetup.source_auxiliary G (insertion P) H) (source_path G P HM) (source_standard G P HM)
 (ArithmeticReadbackShiftSetup.scope_capacity G (insertion P) H) (scope_capacity G P HM) HF HS).
Defined.
Definition new_shift G P n k t (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HS:derives G (scope P n t)) : derives G (ArithmeticShiftOutputSyntax.certificate (shift_bound P) (shift_table P) n k t).
Proof. exact (ArithmeticShiftTotality.shift_total G (scope_bound P) (scope_table P) (shift_bound P) (shift_table P) n k t
 (scope_model G P HM) (shift_model G P HM)
 (ArithmeticReadbackShiftCarrier.scope_shift_capacity G (insertion P) (insertion_conditions G P HM)) HK HS). Defined.
Definition head_transport G P n k t j u a b (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HF:derives G (ArithmeticHeadPathProgram.fact (old_path_bound P) (old_path_table P) n t j u))
 (HI:derives G (shifted P k t a)) (HO:derives G (shifted P k u b)) :
 derives G (ArithmeticHeadPathProgram.fact (new_path_bound P) (new_path_table P) (Succ n) a j b).
Proof. exact (ArithmeticHeadPathShift.transport G (insertion P) (old_path_bound P) (old_path_table P)
 (new_path_bound P) (new_path_table P) j n k t u a b (insertion_conditions G P HM)
 (source_path G P HM) (target_path G P HM) (path_capacity G P HM) HK HF HI HO). Defined.
Definition intermediate_scope G P q n t h a b i j x y (HM:derives G (conditions P))
 (HP:derives G (ArithmeticHeadPathProgram.fact (old_path_bound P) (old_path_table P) n t h (binary (tag q) a b)))
 (HA:derives G (source P n a i x)) (HB:derives G (source P (next q n) b j y))
 (HS:derives G (scope P n (binary (tag q) x y))) : derives G (scope P n (binary (tag q) a b)).
Proof.
 pose proof (ArithmeticScopeViews.node_children G q (scope_bound P) (scope_table P) n x y (scope_model G P HM) HS) as C.
 eapply ArithmeticScopeConstructors.node;[exact (scope_model G P HM)| | |].
 - exact (source_scope G P n a i x HM HA (and_left _ _ _ C)).
 - exact (source_scope G P (next q n) b j y HM HB (and_right _ _ _ C)).
 - eapply ArithmeticReadbackScopeBounds.field_head;[exact (scope_capacity G P HM)|apply reflects|apply reflects];
   first [exact (field_bound G (old_path_table P) (Succ (old_path_bound P)) Context [n;t;h;binary (tag q) a b] 0 HP)
   |exact (field_bound G (old_path_table P) (Succ (old_path_bound P)) Context [n;t;h;binary (tag q) a b] 3 HP)].
Defined.
End ArithmeticStandardShiftCarrier.
Print Assumptions ArithmeticStandardShiftCarrier.source_scope.
Print Assumptions ArithmeticStandardShiftCarrier.intermediate_scope.
Print Assumptions ArithmeticStandardShiftCarrier.new_shift.
Print Assumptions ArithmeticStandardShiftCarrier.head_transport.
