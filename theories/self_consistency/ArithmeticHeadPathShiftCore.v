(** Construct and eliminate the actual intermediate Shift witness. Neither
    a shifted path nor a totality assertion is inserted as an induction premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticReadbackScopeSyntax ArithmeticReadbackShiftSetup
 ArithmeticReadbackShiftCarrier ArithmeticReadbackShift ArithmeticShiftOutputSyntax ArithmeticHeadPathProgram
 ArithmeticHeadPathShiftSyntax ArithmeticHeadPathShiftBounds.
Module ArithmeticHeadPathShiftCore.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax
 ArithmeticReadbackShiftSetup.ArithmeticReadbackShiftSetup
 ArithmeticReadbackShiftCarrier.ArithmeticReadbackShiftCarrier
 ArithmeticHeadPathShiftSyntax.ArithmeticHeadPathShiftSyntax
 ArithmeticHeadPathShiftBounds.ArithmeticHeadPathShiftBounds.
Definition with_intermediate G P V H W K n k t w s j u a b c
 (HM:derives G (conditions P))
 (MT:derives G (ArithmeticHeadPathProgram.model W (out_aux P) (Succ (out_aux_bound P)) K))
 (HC:derives G (Le (limit P V) W))
 (HP:derives G (at_code P V H W K j))
 (HW:derives G (fact (src_aux P) (Succ (src_bound P)) Context [n;t;w;s]))
 (HF:derives G (ArithmeticHeadPathProgram.fact V H n s j u))
 (HK:derives G (Le k n))
 (HI:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;a]))
 (HO:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;u;b]))
 (HB:derives G (Le (ArithmeticHeadPathProgram.query (Succ n) a (Succ j) b) W))
 (HJ:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;s;c])) :
 derives G (ArithmeticHeadPathProgram.fact W K (Succ n) a (Succ j) b).
Proof.
 eapply ArithmeticHeadPathProgram.step;[exact MT| | | | |exact HB].
 - exact (use_at G P V H W K j n k s u c b HP HK HF HJ HO).
 - exact (ArithmeticReadbackShift.readback_transport G WeakRead P n k t w s a c HM HK HW HI HJ).
 - exact (weak_cover G P V W n t w s HM HC HW).
 - exact (intermediate_cover G P V W k s c HC HJ).
Defined.
Definition advance G P V H W K n k t w s j u a b
 (HM:derives G (conditions P))
 (MT:derives G (ArithmeticHeadPathProgram.model W (out_aux P) (Succ (out_aux_bound P)) K))
 (HC:derives G (Le (limit P V) W))
 (HP:derives G (at_code P V H W K j))
 (HW:derives G (fact (src_aux P) (Succ (src_bound P)) Context [n;t;w;s]))
 (HF:derives G (ArithmeticHeadPathProgram.fact V H n s j u))
 (HK:derives G (Le k n))
 (HI:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;a]))
 (HO:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;u;b]))
 (HB:derives G (Le (ArithmeticHeadPathProgram.query (Succ n) a (Succ j) b) W)) : derives G (ArithmeticHeadPathProgram.fact W K (Succ n) a (Succ j) b).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;cbn [rename_formula] in PM;rewrite conditions_rename in PM;cbn [map rename_term] in PM.
 pose proof (renaming _ _ Datatypes.S MT) as PT;cbn [rename_formula] in PT;rewrite ArithmeticHeadPathProgram.model_rename in PT;cbn [map rename_term] in PT.
 pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC;cbn [map rename_term] in PC.
 pose proof (renaming _ _ Datatypes.S HP) as PP;cbn [rename_formula] in PP;rewrite at_rename in PP;cbn [map rename_term] in PP.
 pose proof (renaming _ _ Datatypes.S HW) as PW;cbn [rename_formula] in PW;rewrite fact_rename in PW;cbn [map rename_term] in PW.
 pose proof (renaming _ _ Datatypes.S HF) as PF;cbn [rename_formula] in PF;rewrite ArithmeticHeadPathProgram.fact_rename in PF;cbn [map rename_term] in PF.
 pose proof (renaming _ _ Datatypes.S HK) as PK;cbn [rename_formula] in PK;cbn [map rename_term] in PK.
 pose proof (renaming _ _ Datatypes.S HI) as PI;cbn [rename_formula] in PI;rewrite fact_rename in PI;cbn [map rename_term] in PI.
 pose proof (renaming _ _ Datatypes.S HO) as PO;cbn [rename_formula] in PO;rewrite fact_rename in PO;cbn [map rename_term] in PO.
 pose proof (renaming _ _ Datatypes.S HB) as PB;unfold ArithmeticHeadPathProgram.query in PB;
 cbn [rename_formula] in PB;rewrite invoke_rename in PB;cbn [map rename_term] in PB.
 eapply ex_elim;[exact (new_shift G WeakRead true P n k t w s HM HK HW)|].
 unfold shift_formula;rewrite ArithmeticHeadPathProgram.fact_rename;cbn [rename_term].
 eapply (with_intermediate _ (rename_parameters Datatypes.S P));
 [apply under;exact PM|apply under;exact PT|apply under;exact PC|apply under;exact PP|apply under;exact PW|
 apply under;exact PF|apply under;exact PK|apply under;exact PI|apply under;exact PO|apply under;exact PB|].
 eapply and_right;eapply and_right;apply here.
Defined.
End ArithmeticHeadPathShiftCore.
Print Assumptions ArithmeticHeadPathShiftCore.advance.
