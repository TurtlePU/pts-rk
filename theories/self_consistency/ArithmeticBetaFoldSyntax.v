(** A bounded induction on digits of a pass history. Only the final endpoint, the current input and the intervening term occur in the transitivity query. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticDigitSubstitution ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticNormalHistorySyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticWorkerBodyParallelProgram
 ArithmeticContextualBeta ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTowerRowSyntax.
Module ArithmeticBetaFoldSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation query:=ArithmeticWorkerBodyParallelProgram.query.
Local Abbreviation reach:=ArithmeticWorkerBodyParallelProgram.pass.
Definition pool V:=Add V (ArithmeticNormalHistorySyntax.storage V).
Definition ceiling V:=query (pool V) (pool V) (pool V).
Lemma ceiling_rename V g:rename_term g (ceiling V)=ceiling (rename_term g V).
Proof. unfold ceiling,pool,query;rewrite ArithmeticCallSyntax.invoke_rename;cbn [map rename_term];rewrite ArithmeticNormalHistorySyntax.storage_rename;reflexivity. Qed.
Lemma ceiling_subst V s:subst_term s (ceiling V)=ceiling (subst_term s V).
Proof. unfold ceiling,pool,query;rewrite ArithmeticCallSyntax.invoke_subst;cbn [map subst_term];rewrite ArithmeticNormalHistorySyntax.storage_subst;reflexivity. Qed.
Definition room G V n x y (N:derives G (Le n (pool V))) (X:derives G (Le x (pool V))) (Y:derives G (Le y (pool V))):
 derives G (Le (query n x y) (ceiling V)).
Proof. apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|];cbn [ArithmeticCheckerProgram.tuple_term];apply ArithmeticStructuralCallBounds.pair_monotone;[exact N|apply ArithmeticStructuralCallBounds.pair_monotone;[exact X|apply ArithmeticStructuralCallBounds.pair_monotone;[exact Y|apply reflexive]]]. Defined.
Definition carrier G V:derives G (Le V (ceiling V)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact (ArithmeticCallBounds.call_field G Context [pool V;pool V;pool V] 0)]. Defined.
Record parameters:=Parameters {limit:term; graph:term; depth:term; table:term; length:term; final:term}.
Definition map_fields f P:=Parameters (f (limit P)) (f (graph P)) (f (depth P)) (f (table P)) (f (length P)) (f (final P)).
Local Abbreviation ren f:=(map_fields (rename_term f)).
Local Abbreviation sub f:=(map_fields (subst_term f)).
Definition observation P i x:=ArithmeticBoundedDigits.digitF (table P) (ArithmeticNormalHistorySyntax.width (limit P)) i x.
Definition output P x:=reach (ceiling (limit P)) (graph P) (depth P) x (final P).
Definition point P i x:=Imp (Le i (length P)) (Imp (observation P i x) (output P x)).
Definition at_time P i:=BAll (limit P) (point (ren Datatypes.S P) (shift_term i) (Var 0)).
Definition property P:=at_time (ren Datatypes.S P) (Var 0).
Lemma obs_ren P i x f:rename_formula f (observation P i x)=observation (ren f P) (rename_term f i) (rename_term f x).
Proof. unfold observation;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename;reflexivity. Qed.
Lemma output_ren P x f:rename_formula f (output P x)=output (ren f P) (rename_term f x).
Proof. unfold output;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename,ceiling_rename;reflexivity. Qed.
Lemma output_sub P x s:subst_formula s (output P x)=output (sub s P) (subst_term s x).
Proof. unfold output;rewrite ArithmeticWorkerBodyParallelProgram.pass_subst,ceiling_subst;reflexivity. Qed.
Lemma point_ren P i x f:rename_formula f (point P i x)=point (ren f P) (rename_term f i) (rename_term f x).
Proof. unfold point;cbn [rename_formula];rewrite obs_ren,output_ren;reflexivity. Qed.
Lemma point_sub P i x s:subst_formula s (point P i x)=point (sub s P) (subst_term s i) (subst_term s x).
Proof. unfold point,observation;cbn [subst_formula];rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_subst,output_sub;reflexivity. Qed.
Lemma map_ren P f:ren (lift_rename f) (ren Datatypes.S P)=ren Datatypes.S (ren f P).
Proof. destruct P;unfold map_fields;cbn;f_equal;apply rename_shift. Qed.
Lemma map_sub P f:sub (lift_subst f) (ren Datatypes.S P)=ren Datatypes.S (sub f P).
Proof. destruct P;unfold map_fields;cbn;f_equal;apply ArithmeticDigitSubstitution.lift_shift. Qed.
Lemma map_inst P x:sub (replace_zero x) (ren Datatypes.S P)=P.
Proof. destruct P;unfold map_fields;cbn;f_equal;apply instantiate_shift_term. Qed.
Lemma map_next P:sub next_subst (ren Datatypes.S P)=ren Datatypes.S P.
Proof. destruct P;unfold map_fields;cbn;f_equal;apply next_shift. Qed.
Lemma time_ren P i f:rename_formula f (at_time P i)=at_time (ren f P) (rename_term f i).
Proof. unfold at_time,BAll;cbn [rename_formula rename_term];rewrite point_ren,!rename_shift,map_ren;reflexivity. Qed.
Lemma time_sub P i s:subst_formula s (at_time P i)=at_time (sub s P) (subst_term s i).
Proof. unfold at_time,BAll;cbn [subst_formula subst_term];rewrite point_sub,!ArithmeticDigitSubstitution.lift_shift,map_sub;reflexivity. Qed.
Lemma property_inst P i:inst i (property P)=at_time P i.
Proof. unfold property,inst;rewrite time_sub,map_inst;reflexivity. Qed.
Lemma property_next P:subst_formula next_subst (property P)=at_time (ren Datatypes.S P) (Succ (Var 0)).
Proof. unfold property;rewrite time_sub,map_next;reflexivity. Qed.
Lemma property_bounded P:bounded (property P).
Proof. unfold property,at_time,point;apply bounded_all,bounded_imp;[constructor|apply bounded_imp;[apply ArithmeticBoundedDigits.digit_bounded|apply fact_bounded]]. Qed.
Definition use G P i x (A:derives G (at_time P i)) (X:derives G (Le x (limit P))) (I:derives G (Le i (length P)))
 (D:derives G (observation P i x)):derives G (output P x).
Proof. pose proof (all_elim _ _ x A) as F;unfold inst in F;cbn [subst_formula subst_term replace_zero] in F;rewrite point_sub,!instantiate_shift_term,map_inst in F.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ F X) I) D). Defined.
Definition equal_input G P x y (E:derives G (Eq x y)) (H:derives G (output P x)):derives G (output P y).
Proof. pose proof (eq_subst G x y (output (ren Datatypes.S P) (Var 0))) as F;unfold inst in F;rewrite !output_sub,!map_inst in F;exact (F E H). Defined.
End ArithmeticBetaFoldSyntax.
Print Assumptions ArithmeticBetaFoldSyntax.use.
