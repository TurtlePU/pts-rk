(** Two successive rank-one contractions use ordinary zero-grade substitution
    on their bodies. Compare the sequential output y with a single zero-grade
    replacement x in the extended environment of the retained original body. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticNumericConstructors ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax ArithmeticFusedSpineDuplicate
 ArithmeticWorkerBodyZeroOutputs ArithmeticWorkerBodyZeroProjection ArithmeticSharedEnvironmentAgreement ArithmeticRawReplacementProgram ArithmeticUniformRawInterchange
 ArithmeticOriginalModelExistence ArithmeticModelCarrier ArithmeticSubstitutionFunctionality ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticBinaryConstructors.
Module ArithmeticFusedSpineFusion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation range:=ArithmeticWorkerConstructionSyntax.range_bound.
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation fresh:=(unary TVar Zero).
Local Abbreviation raw_model N T:=(ArithmeticRawReplacementProgram.model (worker_bound N) (syntax_table N) (Succ (syntax_bound N)) T (Succ (worker_bound N))).
Local Abbreviation original N op xs:=(ArithmeticCheckerFacts.fact (syntax_table N) (Succ (syntax_bound N)) op xs).
Local Abbreviation worker N op xs:=(ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) op xs).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition slots N T n k E F u w t h v x (i:nat):=match i with
 |0=>syntax_bound N|1=>syntax_table N|2=>worker_bound N|3=>worker_table N|4=>worker_bound N|5=>T
 |8=>n|9=>Succ k|10=>Ext E u|11=>Ext F w|12=>fresh|13=>h|14=>t|15=>x|16=>v|17=>u|_=>Zero end.
Definition dest (f:nat->term) W R i:=match i with 6=>W|7=>R|_=>f i end.
Definition ceiling f:=Add (f 0) (ArithmeticUniformRawInterchange.limit f).
(** All operational and model premises except the freely constructible final
    comparison model. The second original substitution is the observed one. *)
Definition comparison_inputs (f:nat->term) y:=
 And (ArithmeticCheckerFacts.model (f 0) (f 1) (Succ (f 0)))
 (And (ArithmeticHereditaryFacts.model (f 2) (f 1) (Succ (f 0)) (f 3) (Succ (f 2)))
 (And (ArithmeticRawReplacementProgram.model (f 4) (f 1) (Succ (f 0)) (f 5) (Succ (f 4)))
 (And (ArithmeticHereditaryFacts.fact (f 3) (Succ (f 2)) EnvScope [f 8;f 9;f 10])
 (And (ArithmeticCheckerFacts.fact (f 1) (Succ (f 0)) Scope [f 9;f 12])
 (And (ArithmeticCheckerFacts.fact (f 1) (Succ (f 0)) Scope [Succ (f 9);f 13])
 (And (ArithmeticCheckerFacts.fact (f 1) (Succ (f 0)) Substitute [Zero;f 12;f 13;f 14])
 (And (ArithmeticRawReplacementProgram.fact (f 5) (Succ (f 4)) ArithmeticRawReplacementProgram.Map [f 10;f 11])
 (And (ArithmeticRawReplacementProgram.fact (f 5) (Succ (f 4)) ArithmeticRawReplacementProgram.Replace [f 8;f 10;f 14;f 15])
 (And (ArithmeticRawReplacementProgram.fact (f 5) (Succ (f 4)) ArithmeticRawReplacementProgram.Replace [Succ (f 8);Ext (f 11) fresh;f 13;f 16])
 (And (ArithmeticRawReplacementProgram.fact (f 5) (Succ (f 4)) ArithmeticRawReplacementProgram.Replace [f 8;f 10;f 12;f 17])
 (ArithmeticCheckerFacts.fact (f 1) (Succ (f 0)) Substitute [Zero;f 17;f 16;y]))))))))))).
Lemma comparison_ren f y g:rename_formula g (comparison_inputs f y)=comparison_inputs (fun i=>rename_term g (f i)) (rename_term g y).
Proof. unfold comparison_inputs;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArithmeticHereditaryFacts.model_rename,
 ArithmeticRawReplacementProgram.model_rename,ArithmeticHereditaryFacts.fact_rename,!ArithmeticCheckerFacts.fact_rename,
 !ArithmeticRawReplacementProgram.fact_rename;cbn [map rename_term];rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition compare_at G f y W R (H:derives G (comparison_inputs f y)) (M:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (B:derives G (Le (ceiling f) W)):derives G (Eq (f 15) y).
Proof.
 eapply (ArithmeticSubstitutionFunctionality.substitution_unique G W R Zero (f 17) (f 16));[exact M| |].
 - apply (ArithmeticUniformRawInterchange.construct G (dest f W R)).
   unfold ArithmeticUniformRawInterchange.inputs;cbn [dest].
   do 11 (apply and_intro;[get H|]). apply and_intro;[exact M|].
   eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact B].
 - eapply (ArithmeticModelCarrier.original_fact G (f 0) W (f 1) R);[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact B]|get H|exact M|get H].
Defined.
Definition compare G f y (H:derives G (comparison_inputs f y)):derives G (Eq (f 15) y).
Proof.
 pose proof (renaming _ _ Datatypes.S H) as P;rewrite comparison_ren in P.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (ceiling f) (Succ (ceiling f)))|].
 eapply (compare_at _ (fun i=>shift_term (f i)) (shift_term y) (shift_term (ceiling f)) (Var 0));[apply under;exact P|eapply and_right;apply here|].
 unfold ceiling,shift_term;cbn [rename_term];rewrite ArithmeticUniformRawInterchange.limit_rename;apply reflexive.
Defined.
Definition raw_body_original G I P N T k n J E F u w t h v x y ds (M:derives G (ArithmeticFusedSpineDuplicate.comparison P N))
 (MS:derives G (ArithmeticFusedSpineDuplicate.identity_origin I (src P))) (MI:derives G (ArithmeticFusedSpineDuplicate.identity_origin I N))
 (MT:derives G (raw_model N T)) (ID:derives G (ArithmeticIdentityReplaceSyntax.identity I (Succ k) (Ext J fresh)))
 (NT:derives G (ArithmeticIdentityReplaceSyntax.normal true I (Succ k) t)) (BN:derives G (Le (Succ k) (ArithmeticIdentityReplaceSetup.normal_bound I)))
 (GU:derives G (Le (invoke Scope [Succ k;fresh]) (syntax_bound (src P))))
 (GE:derives G (Le (query EnvScope [Succ k;Succ (Succ k);Ext (Ext J fresh) fresh]) (worker_bound (src P))))
 (SH:derives G (ArithmeticWorkerConstructionSyntax.shifted P (Succ Zero) t h)) (BH:derives G (Le h (range P)))
 (DS:derives G (ArithmeticWorkerBodyZeroOutputs.data (syntax_bound N) (syntax_table N) ds (Succ k) h fresh))
 (OLD:derives G (replaced (src P) Zero (Succ n) (Ext F fresh) t v))
 (SE:derives G (scoped (src P) (Succ n) (Succ (Succ k)) (Ext (Ext F w) fresh)))
 (SC:derives G (scoped N n (Succ k) (Ext E u))) (MAP:derives G (worker N EnvShift [E;F]))
 (SU:derives G (original N Shift [Zero;u;w])) (GM:derives G (Le (query EnvShift [Ext E u;Ext F w]) (worker_bound N)))
 (GG:derives G (Le (query EnvGet [Ext E u;Zero;u]) (worker_bound N)))
 (GV:derives G (Le (query Replace [Zero;n;Ext E u;fresh;u]) (worker_bound N)))
 (NEW:derives G (ArithmeticRawReplacementProgram.fact T (Succ (worker_bound N)) ArithmeticRawReplacementProgram.Replace [n;Ext E u;t;x]))
 (OBS:derives G (original N Substitute [Zero;u;v;y])):derives G (Eq x y).
Proof.
 assert (MN:derives G (conditions N)) by (get M). pose proof (worker_model _ _ MN) as MW. pose proof (original_model _ _ MN) as MO.
 pose proof (ArithmeticFusedSpineDuplicate.original _ I P N T k J t h ds M MS MI MT ID NT BN GU GE SH BH DS) as source_sub.
 pose proof (ArithmeticFusedSpineDuplicate.exported _ P N Zero n (Succ (Succ k)) F w fresh t v h M OLD SE SH BH) as previous.
 pose proof (ArithmeticHereditaryConstructors.shift_extension _ _ _ _ _ _ _ _ _ MW MAP SU GM) as mapped.
 assert (R:derives G (replaced N Zero n (Ext E u) fresh u)).
 { eapply ArithmeticHereditaryConstructors.replace_variable;[exact MW|eapply ArithmeticHereditaryConstructors.get_zero;[exact MW|exact GG]|
 eapply ArithmeticNumericConstructors.zero;[exact MO|eapply and_left;exact (capacities _ _ MN)]|exact GV]. }
 pose (f:=slots N T n k E F u w t h v x). apply (compare G f y).
 unfold comparison_inputs,f;cbn [slots].
 apply and_intro;[exact MO|apply and_intro;[exact MW|apply and_intro;[exact MT|apply and_intro;[exact SC|]]]].
 apply and_intro;[get DS|apply and_intro;[get DS|apply and_intro;[exact source_sub|]]].
 apply and_intro;[eapply (ArithmeticSharedEnvironmentAgreement.map_preserved _ true false);[exact MW|exact MT|exact mapped]|].
 apply and_intro;[exact NEW|].
 apply and_intro;[eapply ArithmeticWorkerBodyZeroProjection.project;[exact MW|exact MT|exact previous]|].
 apply and_intro;[eapply ArithmeticWorkerBodyZeroProjection.project;[exact MW|exact MT|exact R]|].
 exact OBS.
Defined.
Definition raw_body G I P N T k n J E F u w t h v x y ds dy (M:derives G (ArithmeticFusedSpineDuplicate.comparison P N))
 (MS:derives G (ArithmeticFusedSpineDuplicate.identity_origin I (src P))) (MI:derives G (ArithmeticFusedSpineDuplicate.identity_origin I N))
 (MT:derives G (raw_model N T)) (ID:derives G (ArithmeticIdentityReplaceSyntax.identity I (Succ k) (Ext J fresh)))
 (NT:derives G (ArithmeticIdentityReplaceSyntax.normal true I (Succ k) t)) (BN:derives G (Le (Succ k) (ArithmeticIdentityReplaceSetup.normal_bound I)))
 (GU:derives G (Le (invoke Scope [Succ k;fresh]) (syntax_bound (src P))))
 (GE:derives G (Le (query EnvScope [Succ k;Succ (Succ k);Ext (Ext J fresh) fresh]) (worker_bound (src P))))
 (SH:derives G (ArithmeticWorkerConstructionSyntax.shifted P (Succ Zero) t h)) (BH:derives G (Le h (range P)))
 (DS:derives G (ArithmeticWorkerBodyZeroOutputs.data (syntax_bound N) (syntax_table N) ds (Succ k) h fresh))
 (OLD:derives G (replaced (src P) Zero (Succ n) (Ext F fresh) t v))
 (SE:derives G (scoped (src P) (Succ n) (Succ (Succ k)) (Ext (Ext F w) fresh)))
 (SC:derives G (scoped N n (Succ k) (Ext E u))) (MAP:derives G (worker N EnvShift [E;F]))
 (SU:derives G (original N Shift [Zero;u;w])) (GM:derives G (Le (query EnvShift [Ext E u;Ext F w]) (worker_bound N)))
 (GG:derives G (Le (query EnvGet [Ext E u;Zero;u]) (worker_bound N)))
 (GV:derives G (Le (query Replace [Zero;n;Ext E u;fresh;u]) (worker_bound N)))
 (NEW:derives G (ArithmeticRawReplacementProgram.fact T (Succ (worker_bound N)) ArithmeticRawReplacementProgram.Replace [n;Ext E u;t;x]))
 (DY:derives G (ArithmeticWorkerBodyZeroOutputs.data (syntax_bound N) (syntax_table N) dy n v u))
 (OBS:derives G (worker N SubstituteForm [Zero;Zero;n;v;u;y])):derives G (Eq x y).
Proof.
 eapply (raw_body_original G I P N T k n J E F u w t h v x y ds);try assumption.
 assert (MN:derives G (conditions N)) by (get M).
 eapply ArithmeticWorkerBodyZeroOutputs.original_fact;[apply and_intro;[exact (original_model _ _ MN)|exact (worker_model _ _ MN)]|exact DY|exact OBS].
Defined.
Definition body G I P N T k n J E F u w t h v x y ds dy (M:derives G (ArithmeticFusedSpineDuplicate.comparison P N))
 (MS:derives G (ArithmeticFusedSpineDuplicate.identity_origin I (src P))) (MI:derives G (ArithmeticFusedSpineDuplicate.identity_origin I N))
 (MT:derives G (raw_model N T)) (ID:derives G (ArithmeticIdentityReplaceSyntax.identity I (Succ k) (Ext J fresh)))
 (NT:derives G (ArithmeticIdentityReplaceSyntax.normal true I (Succ k) t)) (BN:derives G (Le (Succ k) (ArithmeticIdentityReplaceSetup.normal_bound I)))
 (GU:derives G (Le (invoke Scope [Succ k;fresh]) (syntax_bound (src P))))
 (GE:derives G (Le (query EnvScope [Succ k;Succ (Succ k);Ext (Ext J fresh) fresh]) (worker_bound (src P))))
 (SH:derives G (ArithmeticWorkerConstructionSyntax.shifted P (Succ Zero) t h)) (BH:derives G (Le h (range P)))
 (DS:derives G (ArithmeticWorkerBodyZeroOutputs.data (syntax_bound N) (syntax_table N) ds (Succ k) h fresh))
 (OLD:derives G (replaced (src P) Zero (Succ n) (Ext F fresh) t v))
 (SE:derives G (scoped (src P) (Succ n) (Succ (Succ k)) (Ext (Ext F w) fresh)))
 (SC:derives G (scoped N n (Succ k) (Ext E u))) (MAP:derives G (worker N EnvShift [E;F]))
 (SU:derives G (original N Shift [Zero;u;w])) (GM:derives G (Le (query EnvShift [Ext E u;Ext F w]) (worker_bound N)))
 (GG:derives G (Le (query EnvGet [Ext E u;Zero;u]) (worker_bound N)))
 (GV:derives G (Le (query Replace [Zero;n;Ext E u;fresh;u]) (worker_bound N)))
 (NEW:derives G (replaced N Zero n (Ext E u) t x))
 (DY:derives G (ArithmeticWorkerBodyZeroOutputs.data (syntax_bound N) (syntax_table N) dy n v u))
 (OBS:derives G (worker N SubstituteForm [Zero;Zero;n;v;u;y])):derives G (Eq x y).
Proof.
 eapply (raw_body G I P N T k n J E F u w t h v x y ds dy);try assumption.
 eapply ArithmeticWorkerBodyZeroProjection.project;[eapply (worker_model G N);get M|exact MT|exact NEW].
Defined.
End ArithmeticFusedSpineFusion.
Print Assumptions ArithmeticFusedSpineFusion.body.
Print Assumptions ArithmeticFusedSpineFusion.raw_body.
