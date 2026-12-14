(** Construct the actual lookup destination within one fixed polynomial
    carrier, retaining the map's original Shift certificate for the value. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticCallBounds ArithmeticBinaryConstructors
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors
 ArithmeticEnvironmentLookupShiftConstruction ArithmeticEnvironmentMapSetup ArithmeticMappedLookupSyntax.
Module ArithmeticMappedLookupConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup ArithmeticMappedLookupSyntax.ArithmeticMappedLookupSyntax.
Definition limit P:=ArithmeticEnvironmentLookupShiftConstruction.limit (worker_bound P).
Lemma limit_rename P f : rename_term f (limit P)=limit (rename_parameters f P).
Proof. unfold limit;rewrite ArithmeticEnvironmentLookupShiftConstruction.limit_rename;reflexivity. Qed.
Definition output_model P Y U:=ArithmeticHereditaryFacts.model Y (syntax_table P) (Succ (syntax_bound P)) U (Succ Y).
Lemma output_model_rename P Y U f : rename_formula f (output_model P Y U)=output_model (rename_parameters f P) (rename_term f Y) (rename_term f U).
Proof. unfold output_model;rewrite ArithmeticHereditaryFacts.model_rename;reflexivity. Qed.
Definition zero_value G P Y U k X a v (MT:derives G (output_model P Y U)) (CY:derives G (Le (limit P) Y))
 (BF:derives G (Le (binary GExtend X v) (worker_bound P))) (BV:derives G (Le v (worker_bound P)))
 (HS:derives G (shifted P k a v)) : derives G (certificate P Y U k (binary GExtend X v) Zero a).
Proof.
 eapply introduce;[exact BV| |exact HS].
 eapply ArithmeticHereditaryConstructors.get_zero;[exact MT|].
 eapply ArithmeticEnvironmentLookupShiftConstruction.head_bound;[exact BF|apply zero|exact BV|exact CY].
Defined.
Definition successor_value G P Y U k X a i u (MT:derives G (output_model P Y U)) (CY:derives G (Le (limit P) Y))
 (BF:derives G (Le (binary GExtend X a) (worker_bound P))) (BI:derives G (Le (Succ i) (worker_bound P)))
 (HP:derives G (certificate P Y U k X i u)) : derives G (certificate P Y U k (binary GExtend X a) (Succ i) u).
Proof.
 pose proof (renaming _ _ S MT) as PT;rewrite output_model_rename in PT.
 pose proof (renaming _ _ S CY) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (renaming _ _ S BF) as PF;cbn [rename_formula] in PF;rewrite binary_rename in PF.
 pose proof (renaming _ _ S BI) as PI;cbn [rename_formula rename_term] in PI.
 eapply ex_elim;[exact HP|].
 unfold shift_formula;rewrite certificate_rename;cbn [rename_term];rewrite binary_rename.
 eapply introduce;[eapply and_left;apply here| |eapply and_right;eapply and_right;apply here].
 eapply ArithmeticHereditaryConstructors.get_successor;[apply under;exact PT| |].
 - eapply and_left;eapply and_right;apply here.
 - eapply ArithmeticEnvironmentLookupShiftConstruction.head_bound;[apply under;exact PF|apply under;exact PI|eapply and_left;apply here|apply under;exact PC].
Defined.
Definition parent_bound G W F X v (HE:derives G (Eq F (binary GExtend X v))) (BF:derives G (Le F W)) : derives G (Le X W).
Proof. eapply transitive;[apply forget_successor,first_bound|eapply left_equality;eassumption]. Defined.
Definition entry_bound G W F X v (HE:derives G (Eq F (binary GExtend X v))) (BF:derives G (Le F W)) : derives G (Le v W).
Proof. eapply transitive;[apply forget_successor,second_bound|eapply left_equality;eassumption]. Defined.
End ArithmeticMappedLookupConstruction.
Print Assumptions ArithmeticMappedLookupConstruction.zero_value.
Print Assumptions ArithmeticMappedLookupConstruction.successor_value.
