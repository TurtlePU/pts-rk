(** The two sequential rows of a retained dependent application come from running the combined-environment worker once at a fixed observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticFusedZeroSelection ArithmeticGroundHornSyntax ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticFusedZeroFrameWitnesses ArithmeticFusedFlatPreparation ArithmeticFusedFlatTrace ArithmeticTypedDestinationCarriers ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormal ArithmeticTypedReplacementSyntax StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticJointEnvironment ArithmeticFusedWorkerRow ArithmeticFusedZeroObserved ArithmeticWorkerConstructionSetup ArithmeticIdentityReplaceSetup
 ArithmeticFusedSpineTyping ArithmeticFusedSpineTrace ArithmeticFusedSpineComparison ArithmeticFusedCompactVariableOrigin ArithmeticBinaryConstructors.
Module ArithmeticFusedFlatPair.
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
Definition state I P O K S N Q (f:nat->term):=And (ArithmeticFusedSpineComparison.resources I P N Q (f 8) (f 2) (f 6))
 (And (ArithmeticFusedSpineComparison.input I N Q (f 8) (f 0) (f 2) (f 4) (f 5) (f 6))
 (And (ArithmeticFusedSpineTrace.resources I P N O (f 8))
 (And (ArithmeticFusedFlatTrace.input P O N (f 8) (f 0) (f 2) (f 5) (f 6) (f 10) (f 12))
 (And (ArithmeticFusedFlatTrace.input P O N (f 8) (f 0) (f 2) (f 5) (f 6) (f 11) (f 13))
 (And (ArithmeticFusedSpineTyping.observer S N) (And (conditions K) (And (Le (Ext (f 4) (f 6)) (f 7))
 (And (ArithmeticFusedZeroObserved.room O K S (Succ (f 0)) (f 1) (f 2) (f 3) (f 7) (f 9)) (And (ArithmeticFusedWorkerRow.wf K (f 2) (f 3))
 (And (ArithmeticFusedFlatPreparation.room N (data O (f 8))) (And (Le (syntax_bound K)(syntax_bound N))
 (And (Le (normal_bound K)(normal_bound N)) (And (Le (entry_bound K)(entry_bound N)) (And (typing O (Succ (f 0)) (f 1) (f 10) (f 11)) (ArithmeticJointEnvironment.environment O K K (f 9) Zero (Succ (f 0)) (f 1) (f 2) (f 3) (Ext (f 4) (f 6))))))))))))))))).
Definition move g (f:nat->term):=fun i=>rename_term g (f i).
Lemma state_ren I P O K S N Q f g:rename_formula g (state I P O K S N Q f)=state (upI g I) (upP g P) (rename_parameters g O) (rename_parameters g K)
 (rename_parameters g S) (rename_parameters g N) (rename_parameters g Q) (move g f).
Proof. unfold state,ArithmeticFusedWorkerRow.wf;cbn [rename_formula];rewrite ArithmeticFusedSpineComparison.resources_ren,ArithmeticFusedSpineComparison.input_ren,
 ArithmeticFusedSpineTrace.resources_ren,!ArithmeticFusedFlatTrace.input_ren,ArithmeticFusedSpineTyping.observer_ren,conditions_rename,ArithmeticFusedZeroObserved.room_ren,
 ArithmeticCheckerFacts.fact_rename,ArithmeticFusedFlatPreparation.room_ren,ArithmeticFusedSpineTrace.data_ren,typing_rename,ArithmeticJointEnvironment.environment_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Local Abbreviation joint I P N f J w:=(common I P N (f 0) (f 2) J (f 4) (f 5) (f 6) w).
Local Abbreviation worker N op xs:=(ArithmeticHereditaryFacts.fact (worker_table N)(Succ(worker_bound N)) op xs).
Local Abbreviation sf N n v u x:=(worker N ArithmeticHereditaryProgram.SubstituteForm [Zero;Zero;n;v;u;x]).
Definition sequential N (f:nat->term) x V:=And (sf N (f 2)(f 12)(f 6) x) (sf N (f 2)(f 13)(f 6) V).
Definition flat S (f:nat->term) x V:=And (replaced S Zero (f 2)(Ext (f 4)(f 6))(f 10) x) (replaced S Zero (f 2)(Ext (f 4)(f 6))(f 11) V).
Lemma sequential_ren N f x V g:rename_formula g (sequential N f x V)=sequential (rename_parameters g N)(move g f)(rename_term g x)(rename_term g V).
Proof. unfold sequential;cbn [rename_formula];rewrite !ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Lemma flat_ren S f x V g:rename_formula g (flat S f x V)=flat (rename_parameters g S)(move g f)(rename_term g x)(rename_term g V).
Proof. unfold flat;cbn [rename_formula];rewrite !replaced_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition comparison I P O S N Q (f:nat->term):=And (ArithmeticFusedSpineComparison.resources I P N Q (f 8) (f 2) (f 6))
 (And (ArithmeticFusedSpineComparison.input I N Q (f 8)(f 0)(f 2)(f 4)(f 5)(f 6)) (And (ArithmeticFusedSpineTrace.resources I P N O (f 8))
 (And (ArithmeticFusedFlatTrace.input P O N (f 8)(f 0)(f 2)(f 5)(f 6)(f 10)(f 12))
 (And (ArithmeticFusedFlatTrace.input P O N (f 8)(f 0)(f 2)(f 5)(f 6)(f 11)(f 13))
 (And (ArithmeticFusedSpineTyping.observer S N) (And (ArithmeticHereditaryNormalSyntax.environment N (f 2)(Ext (f 4)(f 6))) (ArithmeticFusedFlatPreparation.room N (data O (f 8))))))))).
Lemma comparison_ren I P O S N Q f g:rename_formula g (comparison I P O S N Q f)=comparison (upI g I)(upP g P)(rename_parameters g O)(rename_parameters g S)(rename_parameters g N)(rename_parameters g Q)(move g f).
Proof. unfold comparison;cbn [rename_formula];rewrite ArithmeticFusedSpineComparison.resources_ren,ArithmeticFusedSpineComparison.input_ren,ArithmeticFusedSpineTrace.resources_ren,
 !ArithmeticFusedFlatTrace.input_ren,ArithmeticFusedSpineTyping.observer_ren,ArithmeticHereditaryNormalSyntax.environment_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedFlatPreparation.room_ren,ArithmeticFusedSpineTrace.data_ren;reflexivity. Qed.
Definition common_state G I P O K S N Q f (H:derives G (state I P O K S N Q f)):derives G (comparison I P O S N Q f).
Proof.
 assert (obs:derives G (ArithmeticFusedSpineTyping.observer S N)) by (get H).
 assert (mn:derives G (conditions N)) by (get obs). assert (mk:derives G (conditions K)) by (get H).
 assert (je:derives G (ArithmeticJointEnvironment.environment O K K (f 9) Zero (Succ(f 0))(f 1)(f 2)(f 3)(Ext (f 4)(f 6)))) by (get H).
 pose proof (ArithmeticTypedDestinationCarriers.normal_environment G K N (f 2)(Ext (f 4)(f 6)) mk mn ltac:(get H) ltac:(get H) ltac:(get H) ltac:(get je)) as env.
 unfold comparison;do 7 (apply and_intro;[first [assumption|get H]|]);get H.
Qed.
Definition both G I P O S N Q f J w x V (H:derives G (comparison I P O S N Q f)) (C:derives G (joint I P N f J w)) (F:derives G (flat S f x V)):
 derives G (sequential N f x V).
Proof.
 assert (obs:derives G (ArithmeticFusedSpineTyping.observer S N)) by (get H).
 assert (ms:derives G (conditions S)) by (get obs). assert (mn:derives G (conditions N)) by (get obs). assert (env:derives G (ArithmeticHereditaryNormalSyntax.environment N (f 2)(Ext (f 4)(f 6)))) by (get H).
 assert (row:forall b v y,derives G (ArithmeticFusedFlatTrace.input P O N (f 8)(f 0)(f 2)(f 5)(f 6) b v)->derives G (replaced S Zero (f 2)(Ext (f 4)(f 6)) b y)->derives G (sf N (f 2) v (f 6) y)).
 { intros b v y old rep. pose proof (ArithmeticTypedDestinationCarriers.worker G S N ArithmeticHereditaryProgram.Replace [Zero;f 2;Ext (f 4)(f 6);b;y] ms mn ltac:(get obs) ltac:(get obs) rep) as high.
   eapply (ArithmeticFusedFlatTrace.construct G I P O N (f 8)(f 0)(f 2) J (f 4)(f 5)(f 6) w b v y).
   unfold ArithmeticFusedFlatTrace.case;do 4 (apply and_intro;[first [assumption|get H]|]);apply and_intro;[eapply ArithmeticHereditaryNormal.replace_normal;[exact mn|exact high|exact env]|get H]. }
 apply and_intro;[exact (row (f 10)(f 12) x ltac:(get H) ltac:(get F))|exact (row (f 11)(f 13) V ltac:(get H) ltac:(get F))].
Qed.
Local Ltac lift_h H h:=pose proof (renaming _ _ Datatypes.S H) as h;rewrite comparison_ren in h.
Local Ltac lift_f F f:=pose proof (renaming _ _ Datatypes.S F) as f;rewrite flat_ren in f.
Definition with_identity G I P O S N Q f J x V (H:derives G (comparison I P O S N Q f))
 (C:derives G (ArithmeticFusedSpineComparison.with_tail I P N (f 0)(f 2) J (f 4)(f 5)(f 6))) (F:derives G (flat S f x V)):derives G (sequential N f x V).
Proof.
 lift_h H h;lift_f F ff;eapply ex_elim;[exact C|];unfold shift_formula;rewrite sequential_ren.
 eapply (both _ (upI Datatypes.S I)(upP Datatypes.S P)(rename_parameters Datatypes.S O)(rename_parameters Datatypes.S S)
 (rename_parameters Datatypes.S N)(rename_parameters Datatypes.S Q)(move Datatypes.S f)(shift_term J)(Var 0));[apply under;exact h|eapply and_right;apply here|apply under;exact ff].
Qed.
Definition compare_flat G I P O S N Q f x V (H:derives G (comparison I P O S N Q f)) (F:derives G (flat S f x V)):derives G (sequential N f x V).
Proof.
 lift_h H h;lift_f F ff;
 eapply ex_elim;[exact (ArithmeticFusedSpineComparison.construct G I P N Q (f 8)(f 0)(f 2)(f 4)(f 5)(f 6) ltac:(get H) ltac:(get H))|];unfold shift_formula;rewrite sequential_ren.
 eapply (with_identity _ (upI Datatypes.S I)(upP Datatypes.S P)(rename_parameters Datatypes.S O)(rename_parameters Datatypes.S S)
 (rename_parameters Datatypes.S N)(rename_parameters Datatypes.S Q)(move Datatypes.S f)(Var 0));[apply under;exact h|eapply and_right;apply here|apply under;exact ff].
Qed.
Definition from_flat G I P O K S N Q f x V (H:derives G (state I P O K S N Q f)) (F:derives G (flat S f x V)):derives G (sequential N f x V).
Proof. exact (compare_flat _ _ _ _ _ _ _ _ _ _ (common_state _ _ _ _ _ _ _ _ _ H) F). Qed.
Definition answer S N (f:nat->term) x V:=And (flat S f x V) (And (typed S (f 2)(f 3) x V) (sequential N f x V)).
Definition result O S N f:=ArithmeticBoundedQuantifierBlocks.exists_block 2 (ArithmeticFusedZeroSelection.width O (Succ (f 0))(f 2)(f 7))
 (answer (up_parameters 2 S)(up_parameters 2 N)(move (fun i=>2+i) f)(Var 1)(Var 0)).
Theorem complete G I P O K S N Q f (H:derives G (state I P O K S N Q f)):derives G (result O S N f).
Proof.
 assert (obs:derives G (ArithmeticFusedSpineTyping.observer S N)) by (get H). assert (trace:derives G (ArithmeticFusedSpineTrace.resources I P N O (f 8))) by (get H).
 assert (src:derives G (ArithmeticFusedFlatTrace.input P O N (f 8)(f 0)(f 2)(f 5)(f 6)(f 10)(f 12))) by (get H).
 pose proof (ArithmeticFusedZeroObserved.within G O K S (Succ(f 0))(f 1)(f 2)(f 3)(f 7)(f 9)(Ext (f 4)(f 6))(f 10)(f 11)
 ltac:(get trace) ltac:(get H) ltac:(get obs) ltac:(get H) ltac:(get H) ltac:(get H) ltac:(get H) ltac:(get src) ltac:(get H)) as run.
 pose (B:=ArithmeticFusedZeroSelection.width O (Succ (f 0))(f 2)(f 7)).
 unfold result;eapply (ArithmeticBoundedBlockMapping.map_block 2 B);[|exact run].
 match goal with |-derives (?A0::?ctx) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 2 B G A0);pose proof (here ctx A0) as pair end.
 unfold answer;assert (fc:derives _ (flat (up_parameters 2 S)(move (fun i=>2+i) f)(Var 1)(Var 0))) by (apply and_intro;get pair).
 apply and_intro;[exact fc|apply and_intro;[unfold typed;apply and_intro;get pair|]].
 eapply (from_flat _ (ArithmeticIdentityReplaceSetup.up_parameters 2 I)(ArithmeticWorkerConstructionSetup.up_parameters 2 P)(up_parameters 2 O)(up_parameters 2 K)(up_parameters 2 S)(up_parameters 2 N)(up_parameters 2 Q)(move (fun i=>2+i) f) (Var 1)(Var 0));
 [pose proof (mv _ H) as hh;rewrite state_ren in hh;exact hh|exact fc].
Qed.
End ArithmeticFusedFlatPair.
Print Assumptions ArithmeticFusedFlatPair.complete.
