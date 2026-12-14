(** One bounded erased endpoint shared by an original substitution row and a
    six-rule erasure row. Read or write the pair without changing its depth. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticEquality ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticDiscreteOrder ArithmeticExistingRawSubstitution ArithmeticRawSubstitutionModelSyntax
 ArithmeticSubstitutionFunctionality ArithmeticModelCarrier ArithmeticCallArguments ArithmeticSourceModelWitnesses.
From ManuscriptArithmeticTyping Require Import TypingViews ErasureFunctionViews.
From ManuscriptErasureSubstitute Require Import RawWrites.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation st := subst_term.
Local Abbreviation sh := shift_term.

Definition result W R V H n k w a t :=
 BEx W (And (sub (sh W) (sh R) (sh k) (sh w) (sh a) (Var 0))
            (erases (sh V) (sh H) (sh n) (sh t) (Var 0))).

Lemma result_ren W R V H n k w a t f :
 rename_formula f (result W R V H n k w a t) =
 result (rn f W) (rn f R) (rn f V) (rn f H) (rn f n) (rn f k) (rn f w) (rn f a) (rn f t).
Proof. unfold result,BEx,sub,original,erases;cbn [rename_formula];rewrite !fact_rename;
 cbn [List.map rn];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.

Lemma result_sub W R V H n k w a t f :
 subst_formula f (result W R V H n k w a t) =
 result (st f W) (st f R) (st f V) (st f H) (st f n) (st f k) (st f w) (st f a) (st f t).
Proof. unfold result,BEx,sub,original,erases;cbn [subst_formula];rewrite !fact_subst;
 cbn [List.map st];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.

Lemma small W R V H n k w a t : bounded (result W R V H n k w a t).
Proof. apply bounded_ex,bounded_and;apply fact_bounded. Qed.

Definition put G W R V H n k w a t b (s:derives G (sub W R k w a b))
 (c:derives G (erases V H n t b)) : derives G (result W R V H n k w a t).
Proof.
 apply (ex_intro _ _ b);unfold inst,sub,original,erases;cbn [subst_formula];rewrite !fact_subst;
 cbn [List.map st replace_zero];rewrite !ArithmeticEquality.instantiate_shift_term.
 apply and_intro;[exact (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 3 s))|apply and_intro;assumption].
Qed.

Definition read G W R V H n k w a t F (d:derives G (result W R V H n k w a t))
 (use:forall J f b, moves G J f -> derives J (sub (rn f W) (rn f R) (rn f k) (rn f w) (rn f a) b) ->
   derives J (erases (rn f V) (rn f H) (rn f n) (rn f t) b) -> derives J (rename_formula f F)) : derives G F.
Proof. eapply ex_elim;[exact d|]. apply (use _ S (Var 0));[intros A D;apply under,renaming,D|
 eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here]. Qed.

(** An assembly receiver may be larger than the recipient for the answer.
    Compare the row it wrote with totality in the smaller original model. *)
Theorem narrow G B S W R U P V H n k w a t b
 (base:derives G (model B S (Succ B))) (dest:derives G (model W R (Succ W)))
 (work:derives G (model U P (Succ U))) (inc:derives G (Le W U))
 (room:derives G (Le (ArithmeticRawSubstitutionModelSyntax.target B) W))
 (arg:derives G (scoped B S n w)) (body:derives G (scoped B S (Succ n) a)) (cut:derives G (Le k n))
 (written:derives G (sub U P k w a b)) (code:derives G (erases V H n t b)):
 derives G (result W R V H n k w a t).
Proof.
 pose (out:=ArithmeticExistingRawSubstitution.construct G B S W R n k w a base dest room arg body cut).
 eapply ex_elim;[exact out|]. unfold shift_formula;rewrite result_ren.
 match goal with |- derives (?H0::?C) _ => pose (mv:=ArithmeticSourceModelWitnesses.under_binder G H0);
 pose (found:=and_right _ _ _ (here C H0)) end.
 pose proof (mv _ work) as big;rewrite model_rename in big.
 pose proof (mv _ dest) as small_table;rewrite model_rename in small_table.
 pose proof (mv _ written) as row;unfold sub,original in row;rewrite fact_rename in row;cbn [List.map] in row.
 pose proof (mv _ code) as coded;rewrite erases_ren in coded.
 pose (included:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (mv _ inc) small_table big found).
 pose (same:=ArithmeticSubstitutionFunctionality.substitution_unique _ _ _ _ _ _ _ _ big row included).
 eapply put;[exact found|eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|apply eq_reflexivity|exact same|exact coded]].
Qed.
Print Assumptions narrow.
