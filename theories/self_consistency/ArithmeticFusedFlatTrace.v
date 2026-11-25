(** Build a sequential substitution directly from the computed flat worker output and its retained source. The cutoff-one shift and both scope certificates are constructed locally. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSpineTrace ArithmeticFusedFlatSubstitution ArithmeticFusedFlatPreparation StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormal
 ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticHereditaryNaturalitySetup
 ArithmeticSubstitutionModelRecovery ArithmeticWorkerBodyZeroOutputs ArithmeticFusedSpineTyping ArithmeticFusedSpineDuplicate ArithmeticRelativeModelCarrier ArithmeticNormalizedProgram
 ArithmeticModelCarrier ArithmeticAuxiliaryScope ArithmeticWorkerBodyRankOneOrigin ArithmeticJointApplicationBounds ArithmeticFusedZeroSelection ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax
 ArithmeticOriginalModelExistence ArithmeticShiftEnvelopes ArithmeticShiftTotality ArithmeticShiftOutputScope ArithmeticShiftOutputSyntax ArithmeticNumericConstructors ArithmeticScopeConstructors ArithmeticDiscreteOrder.
Module ArithmeticFusedFlatTrace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation normal:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation aux:=ArithmeticWorkerConstructionSetup.transport.
Local Abbreviation range:=ArithmeticWorkerConstructionSyntax.range_bound.
Local Abbreviation cw P:=(ArithmeticHereditaryNaturalitySetup.completion_bound (aux P)).
Local Abbreviation ct P:=(ArithmeticHereditaryNaturalitySetup.completion_table (aux P)).
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation fresh:=(unary TVar Zero).
Local Abbreviation upI:=ArithmeticIdentityReplaceSetup.rename_parameters.
Local Abbreviation upP:=ArithmeticWorkerConstructionSetup.rename_parameters.
Local Abbreviation shifted_size:=ArithmeticFusedSpineTrace.shifted_size.
Local Abbreviation data:=ArithmeticFusedSpineTrace.data.
Local Abbreviation resources:=ArithmeticFusedSpineTrace.resources.
Local Abbreviation common:=ArithmeticFusedSpineTyping.common.
Local Abbreviation sf N n v u x:=(ArithmeticHereditaryFacts.fact (worker_table N)(Succ(worker_bound N)) SubstituteForm [Zero;Zero;n;v;u;x]).
Local Abbreviation model:=ArithmeticCheckerFacts.model.
Local Abbreviation syntax N op xs:=(ArithmeticCheckerFacts.fact (syntax_table N) (Succ (syntax_bound N)) op xs).
Local Abbreviation work N op xs:=(ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) op xs).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition input P O N m k n F u t v:=And (normal O (Succ k) t) (And (Le (invoke Scope [Succ k;t]) (syntax_bound O))
 (And (Le (invoke Scope [Succ k;fresh]) (syntax_bound N)) (And (ArithmeticHereditaryNormalSyntax.environment (src P) (Succ n) (Ext F fresh))
 (And (replaced (src P) Zero (Succ n) (Ext F fresh) t v) (And (syntax N Scope [n;u])
 (And (Le (Succ k) m) (And (Le n m) (And (Le u m) (Le v m))))))))).
Lemma input_ren P O N m k n F u t v g:rename_formula g (input P O N m k n F u t v)=input (upP g P) (rename_parameters g O) (rename_parameters g N)
 (rename_term g m) (rename_term g k) (rename_term g n) (rename_term g F) (rename_term g u) (rename_term g t) (rename_term g v).
Proof. unfold input;cbn [rename_formula];rewrite !ArithmeticHereditaryNormalSyntax.normal_rename,!ArithmeticCallSyntax.invoke_rename,
 ArithmeticHereditaryNormalSyntax.environment_rename,replaced_rename,ArithmeticCheckerFacts.fact_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition case I P O N m k n J E F u w t v x:=And (resources I P N O m) (And (input P O N m k n F u t v)
 (And (common I P N k n J E F u w) (And (replaced N Zero n (Ext E u) t x)
 (And (normal N n x) (ArithmeticFusedFlatPreparation.room N (data O m)))))).
Lemma case_ren I P O N m k n J E F u w t v x g:rename_formula g (case I P O N m k n J E F u w t v x)=case (upI g I)(upP g P)(rename_parameters g O)(rename_parameters g N)
 (rename_term g m)(rename_term g k)(rename_term g n)(rename_term g J)(rename_term g E)(rename_term g F)(rename_term g u)(rename_term g w)(rename_term g t)(rename_term g v)(rename_term g x).
Proof. unfold case;cbn [rename_formula];rewrite ArithmeticFusedSpineTrace.resources_ren,input_ren,ArithmeticFusedSpineTyping.common_ren,replaced_rename,ArithmeticBinaryConstructors.binary_rename,
 ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticFusedFlatPreparation.room_ren,ArithmeticFusedSpineTrace.data_ren;reflexivity. Qed.
Definition shifted G I P O N m k n J E F u w t v x Z h (C:derives G (case I P O N m k n J E F u w t v x))
 (MZ:derives G (model (shifted_size O) Z (Succ (shifted_size O)))) (SH:derives G (ArithmeticCheckerFacts.fact Z (Succ (shifted_size O)) Shift [Succ Zero;t;h])):
 derives G (sf N n v u x).
Proof.
 pose proof (and_left _ _ _ C) as R;pose proof (and_left _ _ _ (and_right _ _ _ C)) as H.
 assert (CP:derives G (ArithmeticFusedSpineDuplicate.comparison P N)) by (get R). assert (MP:derives G (ArithmeticWorkerConstructionSetup.conditions P)) by (get CP).
 assert (MI:derives G (ArithmeticIdentityReplaceSetup.conditions I)) by (get R). assert (MO:derives G (conditions O)) by (get R). assert (MN:derives G (conditions N)) by (get CP).
 pose proof (ArithmeticWorkerConstructionSetup.source_conditions _ _ MP) as MW. pose proof (ArithmeticWorkerConstructionSetup.transport_conditions _ _ MP) as MA.
 assert (BO:derives G (Le (shifted_size O) (syntax_bound N))) by (eapply transitive with (t:=cw P);[get R|get CP]).
 assert (BD:derives G (Le h (shifted_size O))) by (apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ Shift [Succ Zero;t;h] 2 SH)).
 assert (OLD:derives G (replaced (src P) Zero (Succ n) (Ext F fresh) t v)) by (get H).
 pose proof (ArithmeticHereditaryNormal.replace_normal G (src P) Zero (Succ n) (Ext F fresh) t v MW OLD ltac:(get H)) as NV.
 pose proof (ArithmeticWorkerBodyRankOneOrigin.scoped G (src P) (Succ n) v MW
 (ArithmeticJointApplicationBounds.worker_field G (src P) Replace [Zero;Succ n;Ext F fresh;t;v] 1 OLD) (ArithmeticJointApplicationBounds.worker_field G (src P) Replace [Zero;Succ n;Ext F fresh;t;v] 4 OLD) NV) as SV.
 assert (SF:derives G (syntax N Scope [Succ k;fresh])).
 { eapply (ArithmeticScopeConstructors.leaf G true _ _ _ Zero Zero);[exact (original_model _ _ MN)|eapply ArithmeticNumericConstructors.zero;[exact (original_model _ _ MN)|eapply and_left;exact (capacities _ _ MN)]|apply ArithmeticSuccessorDeductions.successor_monotone,zero|get H]. }
 pose proof (ArithmeticFusedSpineTrace.source_scope _ O k t MO ltac:(get H) ltac:(get H)) as S0.
 pose proof (ArithmeticShiftOutputScope.output_scope G (syntax_bound O) (syntax_table O) (shifted_size O) Z (Succ k) (Succ Zero) t h (original_model _ _ MO) MZ (reflexive _ _) (ArithmeticSuccessorDeductions.successor_monotone G _ _ (zero G k)) S0 SH) as HS.
 assert (DM:derives G (Le m (data O m))) by (unfold data;ArithmeticFusedZeroSelection.pick).
 assert (DY:derives G (ArithmeticWorkerBodyZeroOutputs.data (syntax_bound N)(syntax_table N)(data O m) n v u)).
 { unfold ArithmeticWorkerBodyZeroOutputs.data;apply and_intro;[get R|apply and_intro].
   - eapply (ArithmeticModelCarrier.original_fact G (syntax_bound (src P)) (syntax_bound N) (syntax_table (src P)) (syntax_table N));[get R|exact (original_model _ _ MW)|exact (original_model _ _ MN)|exact SV].
   - apply and_intro;[get H|do 2 (apply and_intro;[eapply transitive;[get H|exact DM]|]);eapply transitive;[get H|exact DM]]. }
 eapply (ArithmeticFusedFlatPreparation.single G N (data O m) n v u x);[exact MN|get C|exact DY|get C|].
 eapply (ArithmeticFusedFlatSubstitution.ordinary G I P N k n J E F u w t h v x (data O m));[get C| |get C].
 unfold ArithmeticFusedFlatSubstitution.retained.
 apply and_intro;[eapply (ArithmeticRelativeModelCarrier.two_model_fact G (normal_bound O) (ArithmeticIdentityReplaceSetup.normal_bound I) (syntax_bound O) (ArithmeticIdentityReplaceSetup.syntax_bound I)
 (syntax_table O) (ArithmeticIdentityReplaceSetup.syntax_table I) (normal_table O) (ArithmeticIdentityReplaceSetup.normal_table I) ArithmeticNormalizedProgram.Normal);
 [get R|get R|exact (original_model _ _ MO)|exact (ArithmeticIdentityReplaceSetup.original_model _ _ MI)|exact (normal_model _ _ MO)|exact (ArithmeticIdentityReplaceSetup.normal_model _ _ MI)|get H]|].
 apply and_intro;[eapply (ArithmeticModelCarrier.original_fact G (shifted_size O) (cw P) Z (ct P));[get R|exact MZ|exact (ArithmeticHereditaryNaturalitySetup.completion_model _ _ MA)|exact SH]|].
 apply and_intro;[eapply transitive;[exact BD|get R]|].
 apply and_intro;[|exact OLD].
 - unfold ArithmeticWorkerBodyZeroOutputs.data;apply and_intro;[get R|apply and_intro].
   + eapply (ArithmeticModelCarrier.original_fact G (shifted_size O) (syntax_bound N) Z (syntax_table N));[exact BO|exact MZ|exact (original_model _ _ MN)|exact HS].
   + apply and_intro;[exact SF|apply and_intro;[eapply transitive;[get H|exact DM]|apply and_intro;[eapply transitive;[exact BD|unfold data;ArithmeticFusedZeroSelection.pick]|unfold data;ArithmeticFusedZeroSelection.pick]]].
Qed.
Local Ltac lift_case C c:=pose proof (renaming _ _ Datatypes.S C) as c;rewrite case_ren in c.
Definition with_table G I P O N m k n J E F u w t v x Z (C:derives G (case I P O N m k n J E F u w t v x))
 (MZ:derives G (model (shifted_size O) Z (Succ (shifted_size O)))):derives G (sf N n v u x).
Proof.
 pose proof (and_left _ _ _ C) as R;pose proof (and_left _ _ _ (and_right _ _ _ C)) as H.
 assert (MO:derives G (conditions O)) by (get R). pose proof (ArithmeticFusedSpineTrace.source_scope _ O k t MO ltac:(get H) ltac:(get H)) as SC.
 lift_case C pc. pose proof (renaming _ _ Datatypes.S MZ) as pz;rewrite ArithmeticCheckerFacts.model_rename,ArithmeticFusedSpineTrace.shifted_size_ren in pz.
 eapply ex_elim;[exact (ArithmeticShiftTotality.shift_total G (syntax_bound O) (syntax_table O) (shifted_size O) Z (Succ k) (Succ Zero) t (original_model _ _ MO) MZ (reflexive _ _) (ArithmeticSuccessorDeductions.successor_monotone G _ _ (zero G k)) SC)|].
 unfold shift_formula;rewrite ArithmeticHereditaryFacts.fact_rename;cbn [map rename_term].
 eapply (shifted _ (upI Datatypes.S I)(upP Datatypes.S P)(rename_parameters Datatypes.S O)(rename_parameters Datatypes.S N)
 (shift_term m)(shift_term k)(shift_term n)(shift_term J)(shift_term E)(shift_term F)(shift_term u)(shift_term w)(shift_term t)(shift_term v)(shift_term x)(shift_term Z)(Var 0));
 [apply under;exact pc|apply under;exact pz|rewrite <-(ArithmeticFusedSpineTrace.shifted_size_ren O Datatypes.S);do 2 eapply and_right;apply here].
Qed.
Theorem construct G I P O N m k n J E F u w t v x (C:derives G (case I P O N m k n J E F u w t v x)):derives G (sf N n v u x).
Proof.
 lift_case C pc;eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (shifted_size O) (Succ (shifted_size O)))|].
 unfold shift_formula;rewrite ArithmeticHereditaryFacts.fact_rename;cbn [map rename_term].
 eapply (with_table _ (upI Datatypes.S I)(upP Datatypes.S P)(rename_parameters Datatypes.S O)(rename_parameters Datatypes.S N)
 (shift_term m)(shift_term k)(shift_term n)(shift_term J)(shift_term E)(shift_term F)(shift_term u)(shift_term w)(shift_term t)(shift_term v)(shift_term x)(Var 0));
 [apply under;exact pc|rewrite <-(ArithmeticFusedSpineTrace.shifted_size_ren O Datatypes.S);eapply and_right;apply here].
Qed.
End ArithmeticFusedFlatTrace.
Print Assumptions ArithmeticFusedFlatTrace.construct.
