(** One checked carrier for the raw shifted beta equation at every recursive
    edge. Scope of the shifted argument and body is recovered from the three
    actual input shifts and the original scoped operands. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticModelCarrier ArithmeticOriginalModelExistence ArithmeticRawSubstitutionModelSyntax ArithmeticScopeCarrier ArithmeticShiftScope ArithmeticSuperdevelopmentSubstitutionShiftSquare ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticSuperdevelopmentSubstitutionShiftCapacity.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation check:=ArithmeticCheckerFacts.model.
Local Abbreviation raw R C k u t v:=(fact R (Succ C) Substitute [k;u;t;v]).
Local Abbreviation slide R C k t v:=(fact R (Succ C) Shift [k;t;v]).
Local Abbreviation scoped R C n t:=(fact R (Succ C) Scope [n;t]).
Definition middle C:=ArithmeticScopeCarrier.scope_limit (Succ (Succ C)).
Definition limit C:=Add (middle C) (ArithmeticRawSubstitutionModelSyntax.target (middle C)).
Lemma middle_rename C f:rename_term f (middle C)=middle (rename_term f C).
Proof. unfold middle;rewrite ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Lemma limit_rename C f:rename_term f (limit C)=limit (rename_term f C).
Proof. unfold limit;cbn [rename_term];rewrite ArithmeticRawSubstitutionModelSyntax.target_rename,!middle_rename;reflexivity. Qed.
Definition with_table G C R J W T n k u v t s x h
 (M:derives G (check C R (Succ C))) (N:derives G (check W T (Succ W))) (K:derives G (check (middle C) J (Succ (middle C))))
 (B:derives G (Le (limit C) W)) (U:derives G (scoped R C n u)) (A:derives G (scoped R C (Succ n) t))
 (S0:derives G (raw R C Zero u t s)) (X:derives G (slide R C k s x)) (V:derives G (slide R C k u v)) (H:derives G (slide R C (Succ k) t h)):derives G (raw T W Zero v h x).
Proof.
 assert (cover:derives G (Le C (middle C))).
 { do 2 apply ArithmeticCallBounds.forget_successor;apply ArithmeticScopeCarrier.carrier_bound,reflexive. }
 assert (include0:forall op xs,derives G (fact R (Succ C) op xs)->derives G (fact J (Succ (middle C)) op xs)).
 { intros op xs F;eapply ArithmeticModelCarrier.original_fact;[exact cover|exact M|exact K|exact F]. }
 assert (d:derives G (Le n C)) by (apply reflects;exact (field_bound G R (Succ C) Scope [n;u] 0 U)).
 eapply (ArithmeticSuperdevelopmentSubstitutionShiftSquare.original G (middle C) J W T n k u v t s x h);
 [exact K|exact N|eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact B]|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact B]| | |apply include0;exact S0|apply include0;exact X|apply include0;exact V|apply include0;exact H].
 - eapply (ArithmeticShiftScope.scope_shift _ _ _ n k u v);[exact K|apply include0;exact U|apply include0;exact V|].
   apply ArithmeticScopeCarrier.field_limit;[apply successor_monotone,successor_right;exact d|do 2 apply successor_right;apply reflects;exact (field_bound G R (Succ C) Shift [k;u;v] 2 V)].
 - eapply (ArithmeticShiftScope.scope_shift _ _ _ (Succ n) (Succ k) t h);[exact K|apply include0;exact A|apply include0;exact H|].
   apply ArithmeticScopeCarrier.field_limit;[do 2 apply successor_monotone;exact d|do 2 apply successor_right;apply reflects;exact (field_bound G R (Succ C) Shift [Succ k;t;h] 2 H)].
Defined.
Theorem square G C R W T n k u v t s x h
 (M:derives G (check C R (Succ C))) (N:derives G (check W T (Succ W)))
 (B:derives G (Le (limit C) W)) (U:derives G (scoped R C n u)) (A:derives G (scoped R C (Succ n) t))
 (S0:derives G (raw R C Zero u t s)) (X:derives G (slide R C k s x)) (V:derives G (slide R C k u v)) (H:derives G (slide R C (Succ k) t h)):derives G (raw T W Zero v h x).
Proof.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (middle C) (Succ (middle C)))|].
 unfold shift_formula;rewrite fact_rename;cbn [map rename_term].
 eapply (with_table _ (shift_term C) (shift_term R) (Var 0) (shift_term W) (shift_term T) (shift_term n) (shift_term k) (shift_term u) (shift_term v) (shift_term t) (shift_term s) (shift_term x) (shift_term h)).
 3: unfold shift_term;rewrite <-middle_rename;eapply and_right;apply here.
 all: apply under;match goal with |-derives _ _=>match goal with H0:derives _ _|-_=>let e:=fresh in pose proof (renaming _ _ S H0) as e;
 first [rewrite model_rename in e|rewrite fact_rename in e|cbn [rename_formula] in e;rewrite limit_rename in e];exact e end end.
Qed.
End ArithmeticSuperdevelopmentSubstitutionShiftCapacity.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionShiftCapacity.square.
