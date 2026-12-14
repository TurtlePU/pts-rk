(** Fixed-model operations and raw-field bounds for offset lookup maps. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticFormulaActions ArithmeticBinaryConstructors ArithmeticClauseRenaming ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticScopeCarrier ArithmeticLookupScope
 ArithmeticModelCarrier ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax
 ArithmeticOffsetShiftSquareSyntax ArithmeticOffsetShiftSquare ArithmeticIndexOffset ArithmeticIndexOffsetBinder.
Module ArithmeticOffsetLookupOperations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticBinaryConstructors ArithmeticClauseRenaming ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup
 ArithmeticOffsetSubstitutionSyntax.ArithmeticOffsetSubstitutionSyntax.
Definition ready P B R W T:=And (conditions P) (And (model B R (Succ B))
 (And (model W T (Succ W)) (And (Le (ArithmeticScopeCarrier.scope_limit B) (source_bound P))
 (Le (shift_bound P) W)))).
Lemma ready_rename P B R W T f : rename_formula f (ready P B R W T)=
 ready (rename_parameters f P) (rename_term f B) (rename_term f R) (rename_term f W) (rename_term f T).
Proof. unfold ready;cbn [rename_formula];rewrite conditions_rename,!model_rename,ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Definition setup G P B R W T (H:derives G (ready P B R W T)) : derives G (conditions P).
Proof. eapply and_left;exact H. Defined.
Definition source_model G P B R W T (H:derives G (ready P B R W T)) : derives G (model B R (Succ B)).
Proof. eapply and_left;eapply and_right;exact H. Defined.
Definition target_model G P B R W T (H:derives G (ready P B R W T)) : derives G (model W T (Succ W)).
Proof. eapply and_left;eapply and_right;eapply and_right;exact H. Defined.
Definition scope_capacity G P B R W T (H:derives G (ready P B R W T)) :
 derives G (Le (ArithmeticScopeCarrier.scope_limit B) (source_bound P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition shift_capacity G P B R W T (H:derives G (ready P B R W T)) : derives G (Le (shift_bound P) W).
Proof. eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition source_fact G P B R W T op xs (H:derives G (ready P B R W T))
 (HF:derives G (fact R (Succ B) op xs)) : derives G (fact (source_table P) (Succ (source_bound P)) op xs).
Proof. exact (ArithmeticScopeCarrier.lift_fact G B (source_bound P) R (source_table P) op xs
 (scope_capacity G P B R W T H) (source_model G P B R W T H)
 (ArithmeticOffsetSubstitutionSetup.source_model G P (setup G P B R W T H)) HF). Defined.
Definition lookup_scope G P B R W T n D i a (H:derives G (ready P B R W T))
 (HC:derives G (fact R (Succ B) Context [n;D])) (HL:derives G (fact R (Succ B) Lookup [D;i;a])) :
 derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;a]).
Proof. exact (ArithmeticLookupScope.scope_lookup G B (source_bound P) R (source_table P) n D i a
 (scope_capacity G P B R W T H) (source_model G P B R W T H)
 (ArithmeticOffsetSubstitutionSetup.source_model G P (setup G P B R W T H)) HC HL). Defined.
Definition shift G P B R W T n k d t s u v (H:derives G (ready P B R W T))
 (HK:derives G (Le k n)) (HD:derives G (Le d (source_bound P)))
 (ST:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;t]))
 (SS:derives G (fact (source_table P) (Succ (source_bound P)) Scope [Succ n;s]))
 (HS:derives G (fact R (Succ B) Shift [Zero;t;s]))
 (HU:derives G (offset P k d t u)) (HV:derives G (offset P (Succ k) d s v)) :
 derives G (fact T (Succ W) Shift [Zero;u;v]).
Proof.
 pose proof (setup G P B R W T H) as MP.
 exact (ArithmeticModelCarrier.original_fact G (shift_bound P) W (shift_table P) T Shift [Zero;u;v]
 (shift_capacity G P B R W T H) (ArithmeticOffsetSubstitutionSetup.shift_model G P MP) (target_model G P B R W T H)
 (ArithmeticOffsetShiftSquare.shift_transport G P n Zero k d t s u v MP (zero G k) HK ST SS
 (source_fact G P B R W T Shift [Zero;t;s] H HS) HD HU HV)).
Defined.
Definition head_limit P B E A:=invoke Lookup [binary GExtend E A;Add B (source_bound P);offset_bound P].
Lemma head_limit_rename P B E A f : rename_term f (head_limit P B E A)=
 head_limit (rename_parameters f P) (rename_term f B) (rename_term f E) (rename_term f A).
Proof. unfold head_limit;rewrite invoke_rename;cbn [map rename_term];rewrite binary_rename;reflexivity. Qed.
Definition head_bound G P B W E A j b (HC:derives G (Le (head_limit P B E A) W))
 (HJ:derives G (Le j (Add B (source_bound P)))) (HB:derives G (Le b (offset_bound P))) :
 derives G (Le (invoke Lookup [binary GExtend E A;j;b]) W).
Proof. eapply transitive;[|exact HC]. unfold head_limit;apply pair_monotone;[apply reflexive|].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HJ|apply pair_monotone;[exact HB|apply reflexive]]]. Defined.
Definition index_bound G P B R D k d i a j (HD:derives G (Le d (source_bound P)))
 (HL:derives G (fact R (Succ B) Lookup [D;i;a])) (HI:derives G (ArithmeticIndexOffset.offset k d i j)) :
 derives G (Le j (Add B (source_bound P))).
Proof. eapply transitive;[exact (ArithmeticIndexOffsetBinder.output_bound G k d i j HI)|].
 apply ArithmeticAdditionOrder.monotone;[apply reflects;exact (field_bound G R (Succ B) Lookup [D;i;a] 1 HL)|exact HD]. Defined.
End ArithmeticOffsetLookupOperations.
Print Assumptions ArithmeticOffsetLookupOperations.shift.
