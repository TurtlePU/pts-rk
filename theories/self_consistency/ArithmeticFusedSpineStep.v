(** A sequential dependent application whose origin is a single flat spine.
    Construct both comparison traces and the shared environment, run one
    compact zero row on the retained source, and give the actual large
    worker outputs their typing in the requested compact observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticJointEnvironment ArithmeticFusedWorkerRow ArithmeticFusedZeroObserved ArithmeticWorkerConstructionSetup ArithmeticIdentityReplaceSetup
 ArithmeticFusedSpineTyping ArithmeticFusedSpineTrace ArithmeticFusedSpineComparison ArithmeticFusedCompactVariableOrigin ArithmeticBinaryConstructors.
Module ArithmeticFusedSpineStep.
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
(** k, extended source context C, n, D, E, map(E), u, environment bound,
    common visible size m, entry bound L, original b,c, old images v,V,
    actual sequential outputs y,Y. *)
Definition state I P O K S N Q (f:nat->term):=And (ArithmeticFusedSpineComparison.resources I P N Q (f 8) (f 2) (f 6))
 (And (ArithmeticFusedSpineComparison.input I N Q (f 8) (f 0) (f 2) (f 4) (f 5) (f 6))
 (And (ArithmeticFusedSpineTrace.resources I P N O (f 8))
 (And (ArithmeticFusedSpineTrace.input P O N (f 8) (f 0) (f 2) (f 5) (f 6) (f 10) (f 12) (f 14))
 (And (ArithmeticFusedSpineTrace.input P O N (f 8) (f 0) (f 2) (f 5) (f 6) (f 11) (f 13) (f 15))
 (And (ArithmeticFusedSpineTyping.observer S N) (And (conditions K) (And (Le (Ext (f 4) (f 6)) (f 7))
 (And (ArithmeticFusedZeroObserved.room O K S (Succ (f 0)) (f 1) (f 2) (f 3) (f 7) (f 9)) (And (ArithmeticFusedWorkerRow.wf K (f 2) (f 3))
 (And (typing O (Succ (f 0)) (f 1) (f 10) (f 11)) (ArithmeticJointEnvironment.environment O K K (f 9) Zero (Succ (f 0)) (f 1) (f 2) (f 3) (Ext (f 4) (f 6))))))))))))).
Definition move g (f:nat->term):=fun i=>rename_term g (f i).
Lemma state_ren I P O K S N Q f g:rename_formula g (state I P O K S N Q f)=state (upI g I) (upP g P) (rename_parameters g O) (rename_parameters g K)
 (rename_parameters g S) (rename_parameters g N) (rename_parameters g Q) (move g f).
Proof. unfold state,ArithmeticFusedWorkerRow.wf;cbn [rename_formula];rewrite ArithmeticFusedSpineComparison.resources_ren,ArithmeticFusedSpineComparison.input_ren,
 ArithmeticFusedSpineTrace.resources_ren,!ArithmeticFusedSpineTrace.input_ren,ArithmeticFusedSpineTyping.observer_ren,conditions_rename,ArithmeticFusedZeroObserved.room_ren,
 ArithmeticCheckerFacts.fact_rename,typing_rename,ArithmeticJointEnvironment.environment_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Local Abbreviation joint I P N f J w:=(common I P N (f 0) (f 2) J (f 4) (f 5) (f 6) w).
Local Abbreviation side I P N O f b v y h:=(trace I P N (f 0) (f 2) (f 5) (f 6) (f b) h (f v) (f y) (data O (f 8)) (data O (f 8))).
Definition carried S (f:nat->term):=ArithmeticFusedSpineTyping.carried S (f 2) (f 3) (Ext (f 4) (f 6)) (f 10) (f 11) (f 14) (f 15).
Lemma carried_ren S f g:rename_formula g (carried S f)=carried (rename_parameters g S) (move g f).
Proof. unfold carried;rewrite ArithmeticFusedSpineTyping.carried_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition done G I P O K S N Q f J w h c (H:derives G (state I P O K S N Q f)) (COM:derives G (joint I P N f J w))
 (ST:derives G (side I P N O f 10 12 14 h)) (SC:derives G (side I P N O f 11 13 15 c)):derives G (carried S f).
Proof.
 assert (R:derives G (ArithmeticFusedSpineTrace.resources I P N O (f 8))) by (get H).
 assert (B:derives G (ArithmeticFusedSpineTrace.input P O N (f 8) (f 0) (f 2) (f 5) (f 6) (f 10) (f 12) (f 14))) by (get H).
 eapply (ArithmeticFusedSpineTyping.carry G I P O K S N (f 0) (f 1) (f 2) (f 3) J (f 4) (f 5) (f 6) w (f 7) (f 9)
 (f 10) (f 11) h c (f 12) (f 13) (f 14) (f 15) (data O (f 8)) (data O (f 8)) (data O (f 8)) (data O (f 8)));
 first [assumption|get H|get R|get B].
Defined.
Local Ltac lift_state H p:=pose proof (renaming _ _ Datatypes.S H) as p;rewrite state_ren in p.
Local Ltac lift_joint H p:=pose proof (renaming _ _ Datatypes.S H) as p;rewrite ArithmeticFusedSpineTyping.common_ren in p.
Local Ltac fresh_side O m:=rewrite <-(ArithmeticFusedSpineTrace.data_ren O m Datatypes.S);eapply and_right;apply here.
Definition with_subject G I P O K S N Q f J w h (H:derives G (state I P O K S N Q f)) (COM:derives G (joint I P N f J w))
 (ST:derives G (side I P N O f 10 12 14 h)):derives G (carried S f).
Proof.
 lift_state H PH;lift_joint COM PC. pose proof (renaming _ _ Datatypes.S ST) as PT;rewrite ArithmeticFusedSpineTyping.trace_ren,ArithmeticFusedSpineTrace.data_ren in PT.
 eapply ex_elim;[exact (ArithmeticFusedSpineTrace.construct G I P N O (f 8) (f 0) (f 2) (f 5) (f 6) (f 11) (f 13) (f 15) ltac:(get H) ltac:(get H))|].
 unfold shift_formula;rewrite carried_ren.
 eapply (done _ (upI Datatypes.S I) (upP Datatypes.S P) (rename_parameters Datatypes.S O) (rename_parameters Datatypes.S K) (rename_parameters Datatypes.S S)
 (rename_parameters Datatypes.S N) (rename_parameters Datatypes.S Q) (move Datatypes.S f) (shift_term J) (shift_term w) (shift_term h) (Var 0));
 [apply under;exact PH|apply under;exact PC|apply under;exact PT|unfold move;fresh_side O (f 8)].
Defined.
Definition with_common G I P O K S N Q f J w (H:derives G (state I P O K S N Q f)) (COM:derives G (joint I P N f J w)):
 derives G (carried S f).
Proof.
 lift_state H PH;lift_joint COM PC.
 eapply ex_elim;[exact (ArithmeticFusedSpineTrace.construct G I P N O (f 8) (f 0) (f 2) (f 5) (f 6) (f 10) (f 12) (f 14) ltac:(get H) ltac:(get H))|].
 unfold shift_formula;rewrite carried_ren.
 eapply (with_subject _ (upI Datatypes.S I) (upP Datatypes.S P) (rename_parameters Datatypes.S O) (rename_parameters Datatypes.S K) (rename_parameters Datatypes.S S)
 (rename_parameters Datatypes.S N) (rename_parameters Datatypes.S Q) (move Datatypes.S f) (shift_term J) (shift_term w) (Var 0));
 [apply under;exact PH|apply under;exact PC|unfold move;fresh_side O (f 8)].
Defined.
Definition with_identity G I P O K S N Q f J (H:derives G (state I P O K S N Q f))
 (C:derives G (ArithmeticFusedSpineComparison.with_tail I P N (f 0) (f 2) J (f 4) (f 5) (f 6))):derives G (carried S f).
Proof.
 lift_state H PH. eapply ex_elim;[exact C|]. unfold shift_formula;rewrite carried_ren.
 eapply (with_common _ (upI Datatypes.S I) (upP Datatypes.S P) (rename_parameters Datatypes.S O) (rename_parameters Datatypes.S K) (rename_parameters Datatypes.S S)
 (rename_parameters Datatypes.S N) (rename_parameters Datatypes.S Q) (move Datatypes.S f) (shift_term J) (Var 0));[apply under;exact PH|eapply and_right;apply here].
Defined.
Definition carry G I P O K S N Q f (H:derives G (state I P O K S N Q f)):derives G (carried S f).
Proof.
 lift_state H PH. eapply ex_elim;[exact (ArithmeticFusedSpineComparison.construct G I P N Q (f 8) (f 0) (f 2) (f 4) (f 5) (f 6) ltac:(get H) ltac:(get H))|].
 unfold shift_formula;rewrite carried_ren.
 eapply (with_identity _ (upI Datatypes.S I) (upP Datatypes.S P) (rename_parameters Datatypes.S O) (rename_parameters Datatypes.S K) (rename_parameters Datatypes.S S)
 (rename_parameters Datatypes.S N) (rename_parameters Datatypes.S Q) (move Datatypes.S f) (Var 0));[apply under;exact PH|eapply and_right;apply here].
Defined.
Definition recover G I P O K S N Q f (H:derives G (state I P O K S N Q f)):derives G (typed S (f 2) (f 3) (f 14) (f 15)).
Proof. do 2 eapply and_right;exact (carry G I P O K S N Q f H). Defined.
End ArithmeticFusedSpineStep.
Print Assumptions ArithmeticFusedSpineStep.recover.
Print Assumptions ArithmeticFusedSpineStep.carry.
