(** One fixed query carrier covers every shifted head-path clause. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticReadbackShiftSetup ArithmeticReadbackShiftCarrier ArithmeticHeadPathProgram ArithmeticStandardBounds ArithmeticHeadPathShiftSyntax.
Module ArithmeticHeadPathShiftBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticReadbackShiftSetup.ArithmeticReadbackShiftSetup ArithmeticReadbackShiftCarrier.ArithmeticReadbackShiftCarrier
 ArithmeticHeadPathShiftSyntax.ArithmeticHeadPathShiftSyntax.
Definition fields P V:=Succ (Add V (shift_bound P)).
Definition limit P V:=ArithmeticStandardBounds.limit (fields P V).
Lemma fields_rename P V f : rename_term f (fields P V)=fields (rename_parameters f P) (rename_term f V).
Proof. reflexivity. Qed.
Lemma fields_subst P V f : subst_term f (fields P V)=fields (subst_parameters f P) (subst_term f V).
Proof. reflexivity. Qed.
Lemma limit_rename P V f : rename_term f (limit P V)=limit (rename_parameters f P) (rename_term f V).
Proof. unfold limit;rewrite ArithmeticStandardBounds.limit_rename;reflexivity. Qed.
Lemma limit_subst P V f : subst_term f (limit P V)=limit (subst_parameters f P) (subst_term f V).
Proof. unfold limit;rewrite ArithmeticStandardBounds.limit_subst;reflexivity. Qed.
Definition source_cover G P V t (H:derives G (Le t V)) : derives G (Le t (fields P V)).
Proof. apply successor_right;eapply transitive;[exact H|apply extend_right]. Defined.
Definition shift_cover G P V t (H:derives G (Le t (shift_bound P))) : derives G (Le t (fields P V)).
Proof. apply successor_right;eapply transitive;[exact H|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition carrier_cover G P V W (HC:derives G (Le (limit P V) W)) : derives G (Le (fields P V) W).
Proof. apply ArithmeticStandardBounds.source_cover;exact HC. Defined.
Definition root_bound G P V H W n k t j u a b (HC:derives G (Le (limit P V) W))
 (HP:derives G (ArithmeticHeadPathProgram.fact V H n t j u))
 (HI:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;a]))
 (HO:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;u;b])) :
 derives G (Le (ArithmeticHeadPathProgram.query (Succ n) a j b) W).
Proof.
 eapply ArithmeticStandardBounds.head_bound;[exact HC| | | |].
 - apply successor_monotone;eapply transitive;[exact (source_field G V H n t j u 0 HP)|apply extend_right].
 - apply shift_cover;exact (shift_field G P k t a 2 HI).
 - apply source_cover;exact (source_field G V H n t j u 2 HP).
 - apply shift_cover;exact (shift_field G P k u b 2 HO).
Defined.
Definition weak_cover G P V W n t w u (HM:derives G (conditions P)) (HC:derives G (Le (limit P V) W))
 (HF:derives G (fact (src_aux P) (Succ (src_bound P)) Context [n;t;w;u])) : derives G (Le w W).
Proof.
 eapply transitive;[apply shift_cover|exact (carrier_cover G P V W HC)].
 eapply transitive;[apply reflects;exact (field_bound G (src_aux P) (Succ (src_bound P)) Context [n;t;w;u] 2 HF)|exact (source_shift_bound G P HM)].
Defined.
Definition intermediate_cover G P V W k t a (HC:derives G (Le (limit P V) W))
 (HF:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;a])) : derives G (Le a W).
Proof. eapply transitive;[apply shift_cover;exact (shift_field G P k t a 2 HF)|exact (carrier_cover G P V W HC)]. Defined.
End ArithmeticHeadPathShiftBounds.
Print Assumptions ArithmeticHeadPathShiftBounds.root_bound.
Print Assumptions ArithmeticHeadPathShiftBounds.weak_cover.
