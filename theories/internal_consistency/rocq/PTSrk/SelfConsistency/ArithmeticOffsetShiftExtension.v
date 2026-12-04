(** Extend an actual direct offset along the original one-step Shift.
    The next offset is constructed from the original scope; functionality
    identifies its output with the supplied step. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax
 ArithmeticOffsetSubstitutionWitnesses ArithmeticOffsetShiftCoherence ArithmeticShiftFunctionality.
Module ArithmeticOffsetShiftExtension.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup
 ArithmeticOffsetSubstitutionSyntax.ArithmeticOffsetSubstitutionSyntax.

Definition advance G P n k d t u v (HM:derives G (conditions P))
 (HD:derives G (Le (Succ d) (source_bound P))) (HK:derives G (Le k n))
 (HS:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;t]))
 (HU:derives G (offset P k d t u))
 (HV:derives G (fact (raw_source_table P) (Succ (raw_source_bound P)) Shift [k;u;v])) :
 derives G (offset P k (Succ d) t v).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HU) as PU;rewrite offset_rename in PU.
 pose proof (renaming _ _ Datatypes.S HV) as PV;rewrite fact_rename in PV.
 eapply ex_elim;[exact (ArithmeticOffsetSubstitutionWitnesses.construct_one G P n k (Succ d) t HM HD HK HS)|].
 unfold shift_formula;rewrite offset_rename.
 match goal with |-derives ?C _=>assert (HO:derives C
  (offset (rename_parameters Datatypes.S P) (shift_term k) (Succ (shift_term d)) (shift_term t) (Var 0))) end.
 - eapply and_right;apply here.
 - eapply ArithmeticFactTransport.transport;[|exact HO].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[|exact tt]]]].
   eapply ArithmeticShiftFunctionality.shift_unique;
   [exact (raw_source_model _ (rename_parameters Datatypes.S P) (under _ _ _ PM))| |apply under;exact PV].
   exact (ArithmeticOffsetShiftCoherence.adjacent _ (coherence (rename_parameters Datatypes.S P))
    (shift_term k) (shift_term d) (shift_term t) (shift_term u) (Var 0)
    (coherence_conditions _ (rename_parameters Datatypes.S P) (under _ _ _ PM))
    (under _ _ _ PU) HO).
Defined.
End ArithmeticOffsetShiftExtension.
Print Assumptions ArithmeticOffsetShiftExtension.advance.
