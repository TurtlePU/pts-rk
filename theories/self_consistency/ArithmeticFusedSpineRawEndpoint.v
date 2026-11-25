(** One sequential beta body or codomain yields its combined rank-zero
    replacement directly in the fixed earlier worker. Only the argument's
    bare normality and the original substitution trace are used. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFusedRawEndpoint ArithmeticFusedZeroReentry ArithmeticFusedZeroReplaySyntax
 ArithmeticFusedSpineFusion ArithmeticFusedSpineTyping ArithmeticFusedSpineDuplicate ArithmeticFusedSpineHead ArithmeticFusedRankOneEnvironmentReplay
 ArithmeticRawReplacementProgram ArithmeticWorkerConstructionSetup ArithmeticIdentityReplaceSetup ArithmeticHereditaryNormal ArithmeticHereditaryProgram
 ArithmeticHereditaryFacts ArithmeticAdditionOrder ArithmeticFactTransport ArithmeticBinaryConstructors.
Module ArithmeticFusedSpineRawEndpoint.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation common:=ArithmeticFusedSpineTyping.common.
Local Abbreviation trace:=ArithmeticFusedSpineTyping.trace.
Local Abbreviation upI:=ArithmeticIdentityReplaceSetup.rename_parameters.
Local Abbreviation upP:=ArithmeticWorkerConstructionSetup.rename_parameters.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation normal:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation rec:=ArithmeticFusedRawEndpoint.recognizes.
Local Abbreviation raw_model:=ArithmeticFusedZeroReplaySyntax.raw_model.
Local Abbreviation resource:=ArithmeticFusedSpineHead.room.
Local Abbreviation dims:=ArithmeticFusedRankOneEnvironmentReplay.inputs.
Local Abbreviation reserve:=ArithmeticFusedZeroReentry.reserve.
Local Abbreviation scope N n t:=(ArithmeticCheckerFacts.fact (syntax_table N) (Succ (syntax_bound N)) Scope [n;t]).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition recognizes G I P N k n J E F u w t h v y ds dy T (C:derives G (common I P N k n J E F u w))
 (H:derives G (trace I P N k n F u t h v y ds dy)) (MT:derives G (raw_model N (worker_bound N) T)):
 derives G (rec N T n (ext E u) t y).
Proof.
 pose proof (renaming _ _ Datatypes.S C) as PC;rewrite ArithmeticFusedSpineTyping.common_ren in PC.
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite ArithmeticFusedSpineTyping.trace_ren in PH.
 pose proof (renaming _ _ Datatypes.S MT) as PT;unfold raw_model in PT;rewrite ArithmeticRawReplacementProgram.model_rename in PT.
 apply all_intro,imp_intro,imp_intro.
 eapply (ArithmeticFusedSpineFusion.raw_body _ (upI Datatypes.S I) (upP Datatypes.S P) (rename_parameters Datatypes.S N) (shift_term T)
 (shift_term k) (shift_term n) (shift_term J) (shift_term E) (shift_term F) (shift_term u) (shift_term w) (shift_term t)
 (shift_term h) (shift_term v) (Var 0) (shift_term y) (shift_term ds) (shift_term dy));
 first [apply under,under;get PC|apply under,under;get PH|apply under,under;exact PT|apply here].
Defined.
Definition operational N K m n k E t:=And (conditions N) (And (conditions K) (And (reserve K m) (And (Le (syntax_bound K) (syntax_bound N))
 (And (Le (worker_bound K) (worker_bound N)) (And (dims N m n k E) (And (scope N k t) (Le t m))))))).
Lemma operational_ren N K m n k E t g:rename_formula g (operational N K m n k E t)=operational (rename_parameters g N) (rename_parameters g K)
 (rename_term g m) (rename_term g n) (rename_term g k) (rename_term g E) (rename_term g t).
Proof. unfold operational;cbn [rename_formula];rewrite !conditions_rename,ArithmeticFusedZeroReentry.reserve_rename,ArithmeticFusedRankOneEnvironmentReplay.inputs_ren,
 ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Definition data G I P N K m k n J E F u w t h v y ds dy (R:derives G (operational N K m n (Succ k) (ext E u) t))
 (C:derives G (common I P N k n J E F u w)) (H:derives G (trace I P N k n F u t h v y ds dy)) (U:derives G (normal N n u)):
 derives G (ArithmeticFusedRawEndpoint.data N K m n (Succ k) (ext E u) t y).
Proof.
 assert (MN:derives G (conditions N)) by (get R). assert (D:derives G (dims N m n (Succ k) (ext E u))) by (get R).
 apply and_intro;[exact MN|apply and_intro;[get R|apply and_intro]].
 - apply and_intro;[exact (original_model _ _ MN)|apply and_intro;[exact (worker_model _ _ MN)|]].
   do 5 (apply and_intro;[first [get D|get R]|]);get R.
 - apply and_intro;[|apply and_intro;[get R|apply and_intro;get R]].
   eapply ArithmeticFactTransport.transport;[|eapply (ArithmeticHereditaryNormal.substitute_normal _ N Zero Zero n v u y);[exact MN|get H|exact U]].
   split;[apply ArithmeticAdditionOrder.left_zero|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition computed G I P N K m k n J E F u w t h v y ds dy (R:derives G (operational N K m n (Succ k) (ext E u) t))
 (C:derives G (common I P N k n J E F u w)) (H:derives G (trace I P N k n F u t h v y ds dy)) (U:derives G (normal N n u)):
 derives G (ArithmeticFusedRawEndpoint.result K m n (ext E u) t y).
Proof.
 pose proof (data _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R C H U) as D.
 apply (ArithmeticFusedRawEndpoint.model G N (worker_bound N));intros L g mv T MT.
 rewrite ArithmeticFusedRawEndpoint.result_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof (mv _ D) as PD;rewrite ArithmeticFusedRawEndpoint.data_ren,ArithmeticBinaryConstructors.binary_rename in PD.
 pose proof (mv _ C) as PC;rewrite ArithmeticFusedSpineTyping.common_ren in PC;pose proof (mv _ H) as PH;rewrite ArithmeticFusedSpineTyping.trace_ren in PH.
 eapply (ArithmeticFusedRawEndpoint.realize _ (rename_parameters g N) (rename_parameters g K) _ _ _ _ _ _ T);[exact PD|exact MT|eapply recognizes;[exact PC|exact PH|exact MT]].
Defined.
End ArithmeticFusedSpineRawEndpoint.
Print Assumptions ArithmeticFusedSpineRawEndpoint.computed.
