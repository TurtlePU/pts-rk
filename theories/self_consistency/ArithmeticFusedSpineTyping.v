(** Compact typing of the actual sequentially contracted body and classifier.
    Replay the retained source derivation once with a flat environment; the
    larger observer only supplies operations, never a typing of the outputs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax
 ArithmeticRawReplacementProgram ArithmeticFusedSpineDuplicate ArithmeticFusedSpineFusion ArithmeticWorkerBodyZeroOutputs ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticFusedZeroObserved ArithmeticFusedZeroSelection ArithmeticFusedWorkerRow ArithmeticJointEnvironment ArithmeticTypedReplacementSyntax ArithmeticTypedDestinationCarriers
 ArithmeticFusedCompactVariableOrigin ArithmeticFactTransport.
Module ArithmeticFusedSpineTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation range:=ArithmeticWorkerConstructionSyntax.range_bound.
Local Abbreviation upI:=ArithmeticIdentityReplaceSetup.rename_parameters.
Local Abbreviation upP:=ArithmeticWorkerConstructionSetup.rename_parameters.
Local Abbreviation cmp:=ArithmeticFusedSpineDuplicate.comparison.
Local Abbreviation ident:=ArithmeticFusedSpineDuplicate.identity_origin.
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation fresh:=(unary TVar Zero).
Local Abbreviation orig N op xs:=(ArithmeticCheckerFacts.fact (syntax_table N) (Succ (syntax_bound N)) op xs).
Local Abbreviation work N op xs:=(ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) op xs).
Local Abbreviation raw_model N T:=(ArithmeticRawReplacementProgram.model (worker_bound N) (syntax_table N) (Succ (syntax_bound N)) T (Succ (worker_bound N))).
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Lemma cmp_ren P N g:rename_formula g (cmp P N)=cmp (upP g P) (rename_parameters g N).
Proof. unfold cmp;cbn [rename_formula];rewrite ArithmeticWorkerConstructionSetup.conditions_rename,conditions_rename;reflexivity. Qed.
Lemma ident_ren I N g:rename_formula g (ident I N)=ident (upI g I) (rename_parameters g N).
Proof. unfold ident;cbn [rename_formula];rewrite ArithmeticIdentityReplaceSetup.conditions_rename,conditions_rename;reflexivity. Qed.
Definition common I P N k n J E F u w:=And (cmp P N) (And (ident I (src P)) (And (ident I N)
 (And (ArithmeticIdentityReplaceSyntax.identity I (Succ k) (Ext J fresh)) (And (Le (Succ k) (ArithmeticIdentityReplaceSetup.normal_bound I))
 (And (Le (invoke Scope [Succ k;fresh]) (syntax_bound (src P)))
 (And (Le (query EnvScope [Succ k;Succ (Succ k);Ext (Ext J fresh) fresh]) (worker_bound (src P)))
 (And (scoped (src P) (Succ n) (Succ (Succ k)) (Ext (Ext F w) fresh)) (And (scoped N n (Succ k) (Ext E u))
 (And (work N EnvShift [E;F]) (And (orig N Shift [Zero;u;w])
 (And (Le (query EnvShift [Ext E u;Ext F w]) (worker_bound N)) (And (Le (query EnvGet [Ext E u;Zero;u]) (worker_bound N))
 (Le (query Replace [Zero;n;Ext E u;fresh;u]) (worker_bound N)))))))))))))).
Definition trace I P N k n F u t h v y ds dy:=And (ArithmeticIdentityReplaceSyntax.normal true I (Succ k) t)
 (And (ArithmeticWorkerConstructionSyntax.shifted P (Succ Zero) t h) (And (Le h (range P))
 (And (ArithmeticWorkerBodyZeroOutputs.data (syntax_bound N) (syntax_table N) ds (Succ k) h fresh)
 (And (replaced (src P) Zero (Succ n) (Ext F fresh) t v)
 (And (ArithmeticWorkerBodyZeroOutputs.data (syntax_bound N) (syntax_table N) dy n v u) (work N SubstituteForm [Zero;Zero;n;v;u;y])))))).
Lemma common_ren I P N k n J E F u w g:rename_formula g (common I P N k n J E F u w)=
 common (upI g I) (upP g P) (rename_parameters g N) (rename_term g k) (rename_term g n) (rename_term g J) (rename_term g E)
 (rename_term g F) (rename_term g u) (rename_term g w).
Proof. unfold common;cbn [rename_formula];rewrite cmp_ren,!ident_ren,ArithmeticIdentityReplaceSyntax.identity_rename,!scoped_rename,
 ArithmeticHereditaryFacts.fact_rename,ArithmeticCheckerFacts.fact_rename;unfold query;rewrite !ArithmeticCallSyntax.invoke_rename;cbn [map rename_term];
 rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma trace_ren I P N k n F u t h v y ds dy g:rename_formula g (trace I P N k n F u t h v y ds dy)=
 trace (upI g I) (upP g P) (rename_parameters g N) (rename_term g k) (rename_term g n) (rename_term g F) (rename_term g u)
 (rename_term g t) (rename_term g h) (rename_term g v) (rename_term g y) (rename_term g ds) (rename_term g dy).
Proof. unfold trace;cbn [rename_formula];rewrite ArithmeticIdentityReplaceSyntax.normal_rename,ArithmeticWorkerConstructionSyntax.shifted_rename,
 ArithmeticWorkerConstructionSyntax.range_bound_rename,!ArithmeticWorkerBodyZeroOutputs.data_rename,replaced_rename,ArithmeticHereditaryFacts.fact_rename,
 ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition compare G I P N k n J E F u w t h v x y ds dy (C:derives G (common I P N k n J E F u w))
 (H:derives G (trace I P N k n F u t h v y ds dy)) (R:derives G (replaced N Zero n (Ext E u) t x)):derives G (Eq x y).
Proof.
 pose proof (renaming _ _ Datatypes.S C) as PC;rewrite common_ren in PC.
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite trace_ren in PH.
 pose proof (renaming _ _ Datatypes.S R) as PR;rewrite replaced_rename,ArithmeticBinaryConstructors.binary_rename in PR.
 eapply ex_elim;[exact (ArithmeticRawReplacementProgram.exists_model G (worker_bound N) (syntax_table N) (Succ (syntax_bound N)) (Succ (worker_bound N)))|].
 eapply (ArithmeticFusedSpineFusion.body _ (upI Datatypes.S I) (upP Datatypes.S P) (rename_parameters Datatypes.S N) (Var 0) (shift_term k) (shift_term n)
 (shift_term J) (shift_term E) (shift_term F) (shift_term u) (shift_term w) (shift_term t) (shift_term h) (shift_term v) (shift_term x) (shift_term y) (shift_term ds) (shift_term dy));
 first [apply under;get PC|apply under;get PH|apply under;exact PR|eapply and_right;apply here].
Defined.
Definition observer S N:=And (conditions S) (And (conditions N) (And (Le (syntax_bound S) (syntax_bound N)) (Le (worker_bound S) (worker_bound N)))).
Lemma observer_ren S N g:rename_formula g (observer S N)=observer (rename_parameters g S) (rename_parameters g N).
Proof. unfold observer;cbn [rename_formula];rewrite !conditions_rename;reflexivity. Qed.
Definition carried S n D E t A y Y:=And (replaced S Zero n E t y) (And (replaced S Zero n E A Y) (typed S n D y Y)).
Lemma carried_ren S n D E t A y Y g:rename_formula g (carried S n D E t A y Y)=carried (rename_parameters g S) (rename_term g n) (rename_term g D) (rename_term g E) (rename_term g t) (rename_term g A) (rename_term g y) (rename_term g Y).
Proof. unfold carried;cbn [rename_formula];rewrite !replaced_rename,ArithmeticFusedCompactVariableOrigin.typed_ren;reflexivity. Qed.
Definition carried_outputs G I P S N k C n D J E F u w t A h hA v V y Y ds dy sa da x X (M:derives G (observer S N))
 (COM:derives G (common I P N k n J E F u w)) (HT:derives G (trace I P N k n F u t h v y ds dy))
 (HA:derives G (trace I P N k n F u A hA V Y sa da))
 (JX:derives G (ArithmeticTypedReplacementSyntax.point S S (worker_bound S) (worker_table S) Zero (Succ k) C n D (Ext E u) t A x X)):
 derives G (carried S n D (Ext E u) t A y Y).
Proof.
 assert (et:derives G (Eq x y)).
 { eapply (compare G I P N k n J E F u w t h v x y ds dy);[exact COM|exact HT|].
   eapply (ArithmeticTypedDestinationCarriers.worker G S N Replace [Zero;n;Ext E u;t;x]);[get M|get M|get M|get M|get JX]. }
 assert (ea:derives G (Eq X Y)).
 { eapply (compare G I P N k n J E F u w A hA V X Y sa da);[exact COM|exact HA|].
   eapply (ArithmeticTypedDestinationCarriers.worker G S N Replace [Zero;n;Ext E u;A;X]);[get M|get M|get M|get M|get JX]. }
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ JX)];do 4 (split;[apply eq_reflexivity|]);split;[exact et|exact tt]|].
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ JX))];do 4 (split;[apply eq_reflexivity|]);split;[exact ea|exact tt]|].
 apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ JX)))];
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact et|split;[exact ea|exact tt]]]].
 - eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ JX))))];
 split;[apply eq_reflexivity|split;[exact et|exact tt]].
Defined.
Definition outputs G I P S N k C n D J E F u w t A h hA v V y Y ds dy sa da x X (M:derives G (observer S N))
 (COM:derives G (common I P N k n J E F u w)) (HT:derives G (trace I P N k n F u t h v y ds dy))
 (HA:derives G (trace I P N k n F u A hA V Y sa da))
 (JX:derives G (ArithmeticTypedReplacementSyntax.point S S (worker_bound S) (worker_table S) Zero (Succ k) C n D (Ext E u) t A x X)):
 derives G (typed S n D y Y).
Proof. do 2 eapply and_right;exact (carried_outputs G I P S N k C n D J E F u w t A h hA v V y Y ds dy sa da x X M COM HT HA JX). Defined.
Definition carry G I P O K S N k C n D J E F u w B L t A h hA v V y Y ds dy sa da (M:derives G (observer S N))
 (COM:derives G (common I P N k n J E F u w)) (HT:derives G (trace I P N k n F u t h v y ds dy))
 (HA:derives G (trace I P N k n F u A hA V Y sa da))
 (MO:derives G (conditions O)) (MK:derives G (conditions K)) (BE:derives G (Le (Ext E u) B))
 (R:derives G (ArithmeticFusedZeroObserved.room O K S (Succ k) C n D B L)) (WF:derives G (ArithmeticFusedWorkerRow.wf K n D))
 (TY:derives G (typing O (Succ k) C t A)) (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O (Succ k) t))
 (EG:derives G (ArithmeticJointEnvironment.environment O K K L Zero (Succ k) C n D (Ext E u))):derives G (carried S n D (Ext E u) t A y Y).
Proof.
 pose (b:=ArithmeticFusedZeroSelection.width O (Succ k) n B).
 pose proof (push 2 b G _ M) as PM;unfold raise in PM;rewrite observer_ren in PM.
 pose proof (push 2 b G _ COM) as PC;unfold raise in PC;rewrite common_ren in PC.
 pose proof (push 2 b G _ HT) as PT;unfold raise in PT;rewrite trace_ren in PT.
 pose proof (push 2 b G _ HA) as PA;unfold raise in PA;rewrite trace_ren in PA.
 eapply (eliminate 2 b);[|exact (ArithmeticFusedZeroObserved.within G O K S (Succ k) C n D B L (Ext E u) t A MO MK (and_left _ _ _ M) BE R WF TY NF EG)].
 unfold raise;rewrite carried_ren,ArithmeticBinaryConstructors.binary_rename.
 eapply (carried_outputs _ (upI (fun i=>2+i) I) (upP (fun i=>2+i) P) (up_parameters 2 S) (up_parameters 2 N) (up 2 k) (up 2 C) (up 2 n) (up 2 D)
 (up 2 J) (up 2 E) (up 2 F) (up 2 u) (up 2 w) (up 2 t) (up 2 A) (up 2 h) (up 2 hA) (up 2 v) (up 2 V) (up 2 y) (up 2 Y)
 (up 2 ds) (up 2 dy) (up 2 sa) (up 2 da) (Var 1) (Var 0));[apply under;exact PM|apply under;exact PC|apply under;exact PT|apply under;exact PA|].
 match goal with |-derives (?H::?L0) _=>pose proof (here L0 H) as HH;unfold up in HH;rewrite ArithmeticBinaryConstructors.binary_rename in HH;exact HH end.
Defined.
Definition actual G I P O K S N k C n D J E F u w B L t A h hA v V y Y ds dy sa da (M:derives G (observer S N))
 (COM:derives G (common I P N k n J E F u w)) (HT:derives G (trace I P N k n F u t h v y ds dy))
 (HA:derives G (trace I P N k n F u A hA V Y sa da))
 (MO:derives G (conditions O)) (MK:derives G (conditions K)) (BE:derives G (Le (Ext E u) B))
 (R:derives G (ArithmeticFusedZeroObserved.room O K S (Succ k) C n D B L)) (WF:derives G (ArithmeticFusedWorkerRow.wf K n D))
 (TY:derives G (typing O (Succ k) C t A)) (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O (Succ k) t))
 (EG:derives G (ArithmeticJointEnvironment.environment O K K L Zero (Succ k) C n D (Ext E u))):derives G (typed S n D y Y).
Proof. do 2 eapply and_right;exact (carry G I P O K S N k C n D J E F u w B L t A h hA v V y Y ds dy sa da M COM HT HA MO MK BE R WF TY NF EG). Defined.
End ArithmeticFusedSpineTyping.
Print Assumptions ArithmeticFusedSpineTyping.actual.
Print Assumptions ArithmeticFusedSpineTyping.carry.
