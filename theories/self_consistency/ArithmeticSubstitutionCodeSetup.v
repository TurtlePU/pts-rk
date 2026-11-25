(** Fixed capacities and derived binder argument data for an affine ORIGINAL substitution envelope. Output scope is derived from the concrete code reserve. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticStructuralCallBounds
 ArithmeticTermNodesProgram ArithmeticTermNodesPositive ArithmeticShiftNodes ArithmeticShiftScope ArithmeticShiftCodeEnvelope
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticRawExponentBudget ArithmeticReplacementCodeBudget
 ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalCodeEnvelope ArithmeticMultiplicationOrder.
From PTSrk.SelfConsistency Require Import ArithmeticNumeralDeductions ArithmeticExponentLaws.
Module ArithmeticSubstitutionCodeSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Definition cost K b:=ArithmeticNumericEnvelopes.ambient (Add (Add K b) b).
Definition budget K b e s:=ArithmeticReplacementCodeBudget.budget (cost K b) e s.
Definition result K b e s u:=envelope (budget K b e s) u.
Definition scope_head K C:=invoke Scope [K;Exp C].
Definition node_head W b:=ArithmeticTermNodesProgram.query W b.
Definition models W R N H K b C:=And (model W R (Succ W))
 (And (ArithmeticTermNodesProgram.model N H)
 (And (Le (ArithmeticNumericEnvelopes.head_limit (Add K b)) W)
 (And (Le (scope_head K C) W) (Le (node_head W b) N)))).
Lemma cost_rename K b f : rename_term f (cost K b)=cost (rename_term f K) (rename_term f b).
Proof. reflexivity. Qed.
Lemma budget_rename K b e s f : rename_term f (budget K b e s)=budget (rename_term f K) (rename_term f b) (rename_term f e) (rename_term f s).
Proof. reflexivity. Qed.
Lemma result_rename K b e s u f : rename_formula f (result K b e s u)=result (rename_term f K) (rename_term f b) (rename_term f e) (rename_term f s) (rename_term f u).
Proof. reflexivity. Qed.
Lemma scope_head_rename K C f : rename_term f (scope_head K C)=scope_head (rename_term f K) (rename_term f C).
Proof. unfold scope_head;rewrite invoke_rename;reflexivity. Qed.
Lemma node_head_rename W b f : rename_term f (node_head W b)=node_head (rename_term f W) (rename_term f b).
Proof. unfold node_head,ArithmeticTermNodesProgram.query;rewrite invoke_rename;reflexivity. Qed.
Lemma models_rename W R N H K b C f : rename_formula f (models W R N H K b C)=models (rename_term f W) (rename_term f R) (rename_term f N) (rename_term f H) (rename_term f K) (rename_term f b) (rename_term f C).
Proof. unfold models;cbn [rename_formula];rewrite model_rename,ArithmeticTermNodesProgram.model_rename,ArithmeticNumericEnvelopes.head_limit_rename,scope_head_rename,node_head_rename;reflexivity. Qed.
Lemma cost_subst K b f : subst_term f (cost K b)=cost (subst_term f K) (subst_term f b).
Proof. reflexivity. Qed.
Lemma budget_subst K b e s f : subst_term f (budget K b e s)=budget (subst_term f K) (subst_term f b) (subst_term f e) (subst_term f s).
Proof. reflexivity. Qed.
Lemma result_subst K b e s u f : subst_formula f (result K b e s u)=result (subst_term f K) (subst_term f b) (subst_term f e) (subst_term f s) (subst_term f u).
Proof. reflexivity. Qed.
Lemma scope_head_subst K C f : subst_term f (scope_head K C)=scope_head (subst_term f K) (subst_term f C).
Proof. unfold scope_head;rewrite invoke_subst;reflexivity. Qed.
Lemma node_head_subst W b f : subst_term f (node_head W b)=node_head (subst_term f W) (subst_term f b).
Proof. unfold node_head,ArithmeticTermNodesProgram.query;rewrite invoke_subst;reflexivity. Qed.
Definition syntax_model G W R N H K b C (HM:derives G (models W R N H K b C)) : derives G (model W R (Succ W)).
Proof. exact (and_left _ _ _ HM). Defined.
Definition node_model G W R N H K b C (HM:derives G (models W R N H K b C)) : derives G (ArithmeticTermNodesProgram.model N H).
Proof. eapply and_right in HM; exact (and_left _ _ _ HM). Defined.
Definition numeral_capacity G W R N H K b C (HM:derives G (models W R N H K b C)) : derives G (Le (ArithmeticNumericEnvelopes.head_limit (Add K b)) W).
Proof. eapply and_right in HM; eapply and_right in HM; exact (and_left _ _ _ HM). Defined.
Definition scope_capacity G W R N H K b C (HM:derives G (models W R N H K b C)) : derives G (Le (scope_head K C) W).
Proof. eapply and_right in HM; eapply and_right in HM; eapply and_right in HM; exact (and_left _ _ _ HM). Defined.
Definition node_capacity G W R N H K b C (HM:derives G (models W R N H K b C)) : derives G (Le (node_head W b) N).
Proof. eapply and_right in HM; eapply and_right in HM; eapply and_right in HM; eapply and_right in HM; exact HM. Defined.
Definition cost_floor G K b : derives G (Le (numeral 6) (cost K b)).
Proof.
 eapply transitive;[|apply ArithmeticNumericEnvelopes.ambient_lower].
 eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 apply ArithmeticNumeralDeductions.order;lia.
Defined.
Definition context_bound G n s K (HK:derives G (Le (Add n s) K)) : derives G (Le n K).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact HK]. Defined.
Definition context_next G n s K (HS:derives G (Le (Succ Zero) s)) (HK:derives G (Le (Add n s) K)) : derives G (Le (Succ n) K).
Proof.
 eapply transitive;[|exact HK].
 eapply left_equality;[apply ArithmeticExponentLaws.addition_one|].
 apply ArithmeticAdditionOrder.right_monotone;exact HS.
Defined.
Definition lifted_code G W R N H K b C n a v e s
 (HM:derives G (models W R N H K b C))
 (HA:derives G (ArithmeticTermNodesProgram.fact N H a b))
 (HS:derives G (fact R (Succ W) Scope [n;a]))
 (HF:derives G (fact R (Succ W) Shift [Zero;a;v]))
 (HK:derives G (Le (Add n s) K)) (HE:derives G (envelope e a)) :
 derives G (envelope (ArithmeticReplacementCodeBudget.gain (cost K b) e) v).
Proof.
 eapply (ArithmeticShiftCodeEnvelope.bound G W R N H (Add K b) e a n Zero v b).
 - exact (syntax_model G W R N H K b C HM).
 - exact (node_model G W R N H K b C HM).
 - exact (numeral_capacity G W R N H K b C HM).
 - exact HA.
 - exact HS.
 - exact HF.
 - apply ArithmeticAdditionOrder.left_monotone;exact (context_bound G n s K HK).
 - exact HE.
Defined.
Definition lifted_count G W R N H K b C a v
 (HM:derives G (models W R N H K b C))
 (HA:derives G (ArithmeticTermNodesProgram.fact N H a b))
 (HF:derives G (fact R (Succ W) Shift [Zero;a;v])) : derives G (ArithmeticTermNodesProgram.fact N H v b).
Proof.
 eapply ArithmeticShiftNodes.bounded_preserve;
 [exact (syntax_model G W R N H K b C HM)|exact (node_model G W R N H K b C HM)|exact HA|exact HF|apply reflexive|exact (node_capacity G W R N H K b C HM)].
Defined.
Definition lifted_bound G K b C e s v
 (HS:derives G (Le (Succ Zero) s)) (HC:derives G (Le (budget K b e s) C))
 (HV:derives G (envelope (ArithmeticReplacementCodeBudget.gain (cost K b) e) v)) : derives G (Le v (Exp C)).
Proof.
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 eapply enlarge;[|exact HV].
 eapply transitive;[apply ArithmeticReplacementCodeBudget.lift_budget;exact HS|exact HC].
Defined.
Definition lifted_scope G W R N H K b C n a v e s
 (HM:derives G (models W R N H K b C))
 (HA:derives G (fact R (Succ W) Scope [n;a]))
 (HF:derives G (fact R (Succ W) Shift [Zero;a;v]))
 (HS:derives G (Le (Succ Zero) s)) (HK:derives G (Le (Add n s) K))
 (HC:derives G (Le (budget K b e s) C))
 (HV:derives G (envelope (ArithmeticReplacementCodeBudget.gain (cost K b) e) v)) :
 derives G (fact R (Succ W) Scope [Succ n;v]).
Proof.
 eapply ArithmeticShiftScope.scope_shift;[exact (syntax_model G W R N H K b C HM)|exact HA|exact HF|].
 eapply transitive;[|exact (scope_capacity G W R N H K b C HM)].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact (context_next G n s K HS HK)|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact (lifted_bound G K b C e s v HS HC HV)|apply reflexive].
Defined.

End ArithmeticSubstitutionCodeSetup.
