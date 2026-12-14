(** Construct the two actual combined zero-rank replacements for a retained
    spine step. The original body, original codomain and both sequential
    substitution observations suffice before any local typing is sought. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticJointEnvironment ArithmeticFusedWorkerRow ArithmeticFusedZeroObserved ArithmeticWorkerConstructionSetup ArithmeticIdentityReplaceSetup
 ArithmeticFusedSpineTyping ArithmeticFusedSpineTrace ArithmeticFusedSpineComparison ArithmeticFusedCompactVariableOrigin ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSpineRawEndpoint ArithmeticFusedRawEndpoint ArithmeticFusedZeroReentry ArithmeticPolynomialWorkerScope ArithmeticFusedSpineHead.
Module ArithmeticFusedSpineOperations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation upI:=ArithmeticIdentityReplaceSetup.rename_parameters.
Local Abbreviation upP:=ArithmeticWorkerConstructionSetup.rename_parameters.
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation trace:=ArithmeticFusedSpineTyping.trace.
Local Abbreviation common:=ArithmeticFusedSpineTyping.common.
Local Abbreviation data:=ArithmeticFusedSpineTrace.data.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].

(** The original body and codomain and their observed sequential results
    are combined without constructing either result's auxiliary typing. *)
Definition state I P O K N (f:nat->term):=And (ArithmeticFusedSpineComparison.resources I P N K (f 8) (f 2) (f 6))
 (And (ArithmeticFusedSpineComparison.input I N K (f 8) (f 0) (f 2) (f 4) (f 5) (f 6))
 (And (ArithmeticFusedSpineTrace.resources I P N O (f 8))
 (And (ArithmeticFusedSpineTrace.input P O N (f 8) (f 0) (f 2) (f 5) (f 6) (f 10) (f 12) (f 14))
 (And (ArithmeticFusedSpineTrace.input P O N (f 8) (f 0) (f 2) (f 5) (f 6) (f 11) (f 13) (f 15))
 (And (ArithmeticFusedZeroReentry.reserve K (f 8)) (And (Le (ArithmeticPolynomialWorkerScope.capacity (f 8)) (syntax_bound N))
 (And (Le (f 10) (f 8)) (And (Le (f 11) (f 8)) (ArithmeticFusedSpineTyping.observer K N))))))))).
Definition move g (f:nat->term):=fun i=>rename_term g (f i).
Lemma state_ren I P O K N f g:rename_formula g (state I P O K N f)=state (upI g I) (upP g P) (rename_parameters g O)
 (rename_parameters g K) (rename_parameters g N) (move g f).
Proof. unfold state;cbn [rename_formula];rewrite ArithmeticFusedSpineComparison.resources_ren,ArithmeticFusedSpineComparison.input_ren,
 ArithmeticFusedSpineTrace.resources_ren,!ArithmeticFusedSpineTrace.input_ren,ArithmeticFusedZeroReentry.reserve_rename,ArithmeticPolynomialWorkerScope.capacity_rename,ArithmeticFusedSpineTyping.observer_ren;reflexivity. Qed.
Local Abbreviation joint I P N f J w:=(common I P N (f 0) (f 2) J (f 4) (f 5) (f 6) w).
Local Abbreviation side I P N O f b v y h:=(trace I P N (f 0) (f 2) (f 5) (f 6) (f b) h (f v) (f y) (data O (f 8)) (data O (f 8))).

Definition outputs K (f:nat->term):=And (ArithmeticFusedRawEndpoint.result K (f 8) (f 2) (Ext (f 4) (f 6)) (f 10) (f 14))
 (ArithmeticFusedRawEndpoint.result K (f 8) (f 2) (Ext (f 4) (f 6)) (f 11) (f 15)).
Lemma outputs_ren K f g:rename_formula g (outputs K f)=outputs (rename_parameters g K) (move g f).
Proof. unfold outputs;cbn [rename_formula];rewrite !ArithmeticFusedRawEndpoint.result_ren,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition one G I P O K N f J w b v y h (H:derives G (state I P O K N f)) (COM:derives G (joint I P N f J w))
 (TR:derives G (side I P N O f b v y h))
 (X:derives G (ArithmeticFusedSpineTrace.input P O N (f 8) (f 0) (f 2) (f 5) (f 6) (f b) (f v) (f y)))
 (B:derives G (Le (f b) (f 8))):derives G (ArithmeticFusedRawEndpoint.result K (f 8) (f 2) (Ext (f 4) (f 6)) (f b) (f y)).
Proof.
 assert (CP:derives G (ArithmeticFusedSpineComparison.resources I P N K (f 8) (f 2) (f 6))) by (get H).
 assert (HP:derives G (ArithmeticFusedSpineTyping.observer K N)) by (get H).
 assert (MN:derives G (conditions N)) by (get HP).
 assert (IN:derives G (ArithmeticFusedSpineComparison.input I N K (f 8) (f 0) (f 2) (f 4) (f 5) (f 6))) by (get H).
 assert (RC:derives G (ArithmeticFusedSpineTrace.resources I P N O (f 8))) by (get H).
 eapply (ArithmeticFusedSpineRawEndpoint.computed _ I P N K (f 8) (f 0) (f 2) J (f 4) (f 5) (f 6) w (f b) h (f v) (f y));
 [|exact COM|exact TR|get X].
 do 6 (apply and_intro;[first [get H|get HP|get IN]|]);apply and_intro;[|exact B].
 eapply (ArithmeticPolynomialWorkerScope.from_normal _ O (f 8));[get RC|exact (original_model _ _ MN)|get H|get X|exact B|get X].
Defined.
Definition done G I P O K N f J w h c (H:derives G (state I P O K N f)) (COM:derives G (joint I P N f J w))
 (ST:derives G (side I P N O f 10 12 14 h)) (SC:derives G (side I P N O f 11 13 15 c)):derives G (outputs K f).
Proof.
 apply and_intro;[eapply (one _ I P O K N f _ _ 10 12 14 h);[exact H|exact COM|exact ST|get H|get H]|
 eapply (one _ I P O K N f _ _ 11 13 15 c);[exact H|exact COM|exact SC|get H|get H]].
Defined.
Local Ltac lift_state H p:=pose proof (renaming _ _ Datatypes.S H) as p;rewrite state_ren in p.
Local Ltac lift_joint H p:=pose proof (renaming _ _ Datatypes.S H) as p;rewrite ArithmeticFusedSpineTyping.common_ren in p.
Local Ltac fresh_side O m:=rewrite <-(ArithmeticFusedSpineTrace.data_ren O m Datatypes.S);eapply and_right;apply here.
Definition with_subject G I P O K N f J w h (H:derives G (state I P O K N f)) (COM:derives G (joint I P N f J w))
 (ST:derives G (side I P N O f 10 12 14 h)):derives G (outputs K f).
Proof.
 lift_state H PH;lift_joint COM PC. pose proof (renaming _ _ Datatypes.S ST) as PT;rewrite ArithmeticFusedSpineTyping.trace_ren,ArithmeticFusedSpineTrace.data_ren in PT.
 eapply ex_elim;[exact (ArithmeticFusedSpineTrace.construct G I P N O (f 8) (f 0) (f 2) (f 5) (f 6) (f 11) (f 13) (f 15) ltac:(get H) ltac:(get H))|].
 unfold shift_formula;rewrite outputs_ren.
 eapply (done _ (upI Datatypes.S I) (upP Datatypes.S P) (rename_parameters Datatypes.S O) (rename_parameters Datatypes.S K)
 (rename_parameters Datatypes.S N) (move Datatypes.S f) (shift_term J) (shift_term w) (shift_term h) (Var 0));
 [apply under;exact PH|apply under;exact PC|apply under;exact PT|unfold move;fresh_side O (f 8)].
Defined.
Definition with_common G I P O K N f J w (H:derives G (state I P O K N f)) (COM:derives G (joint I P N f J w)):
 derives G (outputs K f).
Proof.
 lift_state H PH;lift_joint COM PC.
 eapply ex_elim;[exact (ArithmeticFusedSpineTrace.construct G I P N O (f 8) (f 0) (f 2) (f 5) (f 6) (f 10) (f 12) (f 14) ltac:(get H) ltac:(get H))|].
 unfold shift_formula;rewrite outputs_ren.
 eapply (with_subject _ (upI Datatypes.S I) (upP Datatypes.S P) (rename_parameters Datatypes.S O) (rename_parameters Datatypes.S K)
 (rename_parameters Datatypes.S N) (move Datatypes.S f) (shift_term J) (shift_term w) (Var 0));
 [apply under;exact PH|apply under;exact PC|unfold move;fresh_side O (f 8)].
Defined.
Definition with_identity G I P O K N f J (H:derives G (state I P O K N f))
 (C:derives G (ArithmeticFusedSpineComparison.with_tail I P N (f 0) (f 2) J (f 4) (f 5) (f 6))):derives G (outputs K f).
Proof.
 lift_state H PH. eapply ex_elim;[exact C|]. unfold shift_formula;rewrite outputs_ren.
 eapply (with_common _ (upI Datatypes.S I) (upP Datatypes.S P) (rename_parameters Datatypes.S O) (rename_parameters Datatypes.S K)
 (rename_parameters Datatypes.S N) (move Datatypes.S f) (shift_term J) (Var 0));[apply under;exact PH|eapply and_right;apply here].
Defined.
Definition carry G I P O K N f (H:derives G (state I P O K N f)):derives G (outputs K f).
Proof.
 lift_state H PH. eapply ex_elim;[exact (ArithmeticFusedSpineComparison.construct G I P N K (f 8) (f 0) (f 2) (f 4) (f 5) (f 6) ltac:(get H) ltac:(get H))|].
 unfold shift_formula;rewrite outputs_ren.
 eapply (with_identity _ (upI Datatypes.S I) (upP Datatypes.S P) (rename_parameters Datatypes.S O) (rename_parameters Datatypes.S K)
 (rename_parameters Datatypes.S N) (move Datatypes.S f) (Var 0));[apply under;exact PH|eapply and_right;apply here].
Defined.
End ArithmeticFusedSpineOperations.
Print Assumptions ArithmeticFusedSpineOperations.carry.
