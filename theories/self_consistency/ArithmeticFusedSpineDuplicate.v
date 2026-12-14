(** Insert a slot immediately below the newest variable. In the identity
    environment, duplicating that newest variable turns a shift at cutoff one
    into an original substitution at cutoff zero whose output is the original
    body. This supplies the source side of the substitution-interchange proof. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticCallBounds ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryCarrier
 ArithmeticHereditaryConstructors ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironmentRoots
 ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionOperations ArithmeticInputReplacementSyntax ArithmeticInputReplacement
 ArithmeticEnvironmentInsertionProgram ArithmeticEnvironmentInsertionLift ArithmeticEnvironmentInsertionConstructors ArithmeticInsertionShiftSyntax
 ArithmeticBinaryConstructors ArithmeticTypedSingleReplacement ArithmeticHereditaryNaturalitySetup ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax
 ArithmeticIdentityReplaceOperations ArithmeticIdentityReplacementTotality ArithmeticWorkerBodyZeroOutputs ArithmeticWorkerBodyZeroProjection ArithmeticRawSingleSubstitution
 ArithmeticRawReplacementProgram ArithmeticNumericConstructors ArithmeticScopeConstructors.
Module ArithmeticFusedSpineDuplicate.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation aux:=ArithmeticWorkerConstructionSetup.transport.
Local Abbreviation range:=ArithmeticWorkerConstructionSyntax.range_bound.
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation fresh:=(unary TVar Zero).
Definition insert G P J n F u z (M:derives G (ArithmeticInputReplacementSyntax.conditions P J))
 (OLD:derives G (Le (Ext F z) (range P)))
 (ST:derives G (ArithmeticWorkerConstructionSyntax.rooted P n (Ext (Ext F u) z))):
 derives G (ArithmeticInputReplacementSyntax.inserted P J (Succ Zero) (Ext F z) (Ext (Ext F u) z)).
Proof.
 pose proof (ArithmeticInputReplacementSyntax.core_conditions _ _ _ M) as MP.
 pose proof (ArithmeticInputReplacementSyntax.insert_model _ _ _ M) as MJ.
 pose proof (ArithmeticWorkerConstructionOperations.state_bound G P n _ MP ST) as NEW.
 eapply ArithmeticEnvironmentInsertionConstructors.step;[exact MJ| |].
 - eapply ArithmeticEnvironmentInsertionLift.at_zero;[exact MJ|apply reflexive|eapply transitive;[apply ArithmeticCallBounds.forget_successor;apply ArithmeticBinaryConstructors.first_bound|exact NEW]].
 - eapply ArithmeticInsertionShiftSyntax.head_bound;[|exact OLD|exact NEW|apply reflexive].
   eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|eapply transitive;[apply ArithmeticBinaryConstructors.second_bound|exact NEW]].
Defined.
Definition skip G P r n k F u z t v h (M:derives G (ArithmeticWorkerConstructionSetup.conditions P))
 (old:derives G (replaced (src P) r (Succ n) (Ext F z) t v))
 (SE:derives G (scoped (src P) (Succ n) k (Ext (Ext F u) z)))
 (SH:derives G (ArithmeticWorkerConstructionSyntax.shifted P (Succ Zero) t h)) (BH:derives G (Le h (range P))):
 derives G (ArithmeticInputReplacementSyntax.target_call P r (Succ n) (Ext (Ext F u) z) h v).
Proof.
 pose proof (renaming _ _ Datatypes.S M) as PM;rewrite ArithmeticWorkerConstructionSetup.conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S old) as PO;rewrite replaced_rename,ArithmeticBinaryConstructors.binary_rename in PO.
 pose proof (renaming _ _ Datatypes.S SE) as PE;rewrite scoped_rename,!ArithmeticBinaryConstructors.binary_rename in PE.
 pose proof (renaming _ _ Datatypes.S SH) as PS;rewrite ArithmeticWorkerConstructionSyntax.shifted_rename in PS.
 pose proof (renaming _ _ Datatypes.S BH) as PB;cbn [rename_formula] in PB;rewrite ArithmeticWorkerConstructionSyntax.range_bound_rename in PB.
 pose (d:=ArithmeticInputReplacementSyntax.insertion_bound P).
 eapply ex_elim;[exact (ArithmeticEnvironmentInsertionProgram.exists_model G d (Succ d))|];unfold shift_formula;rewrite ArithmeticInputReplacementSyntax.target_call_rename,
 !ArithmeticBinaryConstructors.binary_rename.
 pose (J:=ArithmeticWorkerConstructionSetup.rename_parameters Datatypes.S P).
 match goal with |-derives ?K _=>assert (MX:derives K (ArithmeticInputReplacementSyntax.conditions J (Var 0))) by
 (apply and_intro;[apply under;exact PM|eapply and_right;apply here]);
 assert (root:derives K (ArithmeticWorkerConstructionSyntax.rooted J (Succ (shift_term n)) (Ext (Ext (shift_term F) (shift_term u)) (shift_term z)))) by
 (eapply ArithmeticTypedEnvironmentRoots.seed;[apply under;exact PM|apply under;exact PE]) end.
 eapply ArithmeticInputReplacement.construct;[exact MX|apply under;exact PO|apply ArithmeticSuccessorDeductions.successor_monotone,zero|exact root| |apply under;exact PS|apply under;exact PB].
 eapply insert;[exact MX| |exact root].
 eapply transitive;[eapply (ArithmeticWorkerConstructionOperations.source_field _ J Replace [shift_term r;Succ (shift_term n);Ext (shift_term F) (shift_term z);shift_term t;shift_term v] 2);apply under;exact PO|
 eapply ArithmeticWorkerConstructionOperations.source_worker_cover;apply under;exact PM].
Defined.
Definition comparison P N:=And (ArithmeticWorkerConstructionSetup.conditions P) (And (conditions N)
 (And (Le (ArithmeticHereditaryNaturalitySetup.completion_bound (aux P)) (syntax_bound N)) (Le (ArithmeticWorkerConstructionSetup.destination_bound P) (worker_bound N)))).
Definition exported G P N r n k F u z t v h (M:derives G (comparison P N)) (old:derives G (replaced (src P) r (Succ n) (Ext F z) t v))
 (SE:derives G (scoped (src P) (Succ n) k (Ext (Ext F u) z)))
 (SH:derives G (ArithmeticWorkerConstructionSyntax.shifted P (Succ Zero) t h)) (BH:derives G (Le h (range P))):
 derives G (replaced N r (Succ n) (Ext (Ext F u) z) h v).
Proof.
 eapply (ArithmeticTypedSingleReplacement.export G P N Replace);
 [exact (and_left _ _ _ M)|eapply and_left;eapply and_right;exact M|eapply and_left;do 2 eapply and_right;exact M|
 do 3 eapply and_right;exact M|exact (skip _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ M) old SE SH BH)].
Defined.
Definition identity_origin I K:=And (ArithmeticIdentityReplaceSetup.conditions I) (And (conditions K)
 (And (Le (ArithmeticIdentityReplaceSetup.syntax_bound I) (syntax_bound K)) (Le (ArithmeticIdentityReplaceSetup.worker_bound I) (worker_bound K)))).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition old_fact G I K op xs (M:derives G (identity_origin I K)) (A:derives G (ArithmeticHereditaryFacts.fact
 (ArithmeticIdentityReplaceSetup.worker_table I) (Succ (ArithmeticIdentityReplaceSetup.worker_bound I)) op xs)):
 derives G (ArithmeticHereditaryFacts.fact (worker_table K) (Succ (worker_bound K)) op xs).
Proof.
 assert (MI:derives G (ArithmeticIdentityReplaceSetup.conditions I)) by (get M). assert (MK:derives G (conditions K)) by (get M).
 eapply (ArithmeticHereditaryCarrier.two_model_fact G (ArithmeticIdentityReplaceSetup.worker_bound I) (worker_bound K)
 (ArithmeticIdentityReplaceSetup.syntax_bound I) (syntax_bound K) (ArithmeticIdentityReplaceSetup.syntax_table I) (syntax_table K)
 (ArithmeticIdentityReplaceSetup.worker_table I) (worker_table K) op xs);[get M|get M|exact (ArithmeticIdentityReplaceSetup.original_model _ _ MI)|exact (original_model _ _ MK)|
 exact (ArithmeticIdentityReplaceSetup.worker_model _ _ MI)|exact (worker_model _ _ MK)|exact A].
Defined.
Definition original G I P N T n F t h w (M:derives G (comparison P N)) (M0:derives G (identity_origin I (src P)))
 (MN:derives G (identity_origin I N)) (MT:derives G (ArithmeticRawReplacementProgram.model (worker_bound N) (syntax_table N) (Succ (syntax_bound N)) T (Succ (worker_bound N))))
 (ID:derives G (ArithmeticIdentityReplaceSyntax.identity I (Succ n) (Ext F fresh))) (NT:derives G (ArithmeticIdentityReplaceSyntax.normal true I (Succ n) t))
 (BN:derives G (Le (Succ n) (ArithmeticIdentityReplaceSetup.normal_bound I)))
 (GU:derives G (Le (invoke Scope [Succ n;fresh]) (syntax_bound (src P))))
 (GE:derives G (Le (query EnvScope [Succ n;Succ (Succ n);Ext (Ext F fresh) fresh]) (worker_bound (src P))))
 (SH:derives G (ArithmeticWorkerConstructionSyntax.shifted P (Succ Zero) t h)) (BH:derives G (Le h (range P)))
 (D:derives G (ArithmeticWorkerBodyZeroOutputs.data (syntax_bound N) (syntax_table N) w (Succ n) h fresh)):
 derives G (ArithmeticCheckerFacts.fact (syntax_table N) (Succ (syntax_bound N)) Substitute [Zero;fresh;h;t]).
Proof.
 assert (MI:derives G (ArithmeticIdentityReplaceSetup.conditions I)) by (get M0). assert (MK:derives G (conditions (src P))) by (get M0).
 assert (MO:derives G (conditions N)) by (get M).
 pose proof (old_fact G I (src P) Replace [Zero;Succ n;Ext F fresh;t;t] M0
 (ArithmeticIdentityReplacementTotality.replace_identity G true I Zero (Succ n) (Ext F fresh) t MI (zero _ _) NT ID)) as OLD.
 pose proof (old_fact G I N Identity [Succ n;Ext F fresh] MN (ArithmeticIdentityReplaceOperations.source_fact _ _ _ _ MI ID)) as IO.
 pose proof (old_fact G I (src P) EnvScope [Succ n;Succ n;Ext F fresh] M0
 (ArithmeticIdentityReplaceOperations.source_fact _ _ _ _ MI (ArithmeticIdentityReplaceOperations.scoped_identity _ _ _ _ MI BN ID))) as SO.
 assert (SV:derives G (ArithmeticCheckerFacts.fact (syntax_table (src P)) (Succ (syntax_bound (src P))) Scope [Succ n;fresh])).
 { eapply (ArithmeticScopeConstructors.leaf G true _ _ _ Zero Zero);[exact (original_model _ _ MK)|eapply ArithmeticNumericConstructors.zero;[exact (original_model _ _ MK)|eapply and_left;exact (capacities _ _ MK)]|
 apply ArithmeticSuccessorDeductions.successor_monotone,zero|exact GU]. }
 pose proof (ArithmeticHereditaryConstructors.scope_extension _ _ _ _ _ _ _ _ _ (worker_model _ _ MK) SO SV GE) as SE.
 pose proof (exported _ P N Zero n (Succ (Succ n)) F fresh fresh t t h M OLD SE SH BH) as DUP.
 eapply (ArithmeticRawSingleSubstitution.single G (syntax_bound N) (syntax_table N) (worker_bound N) T (worker_table N) w (Succ n) (Ext F fresh));
 [exact (original_model _ _ MO)|exact MT|exact (worker_model _ _ MO)|exact IO|get D|get D|get D|
 eapply ArithmeticWorkerBodyZeroProjection.project;[exact (worker_model _ _ MO)|exact MT|exact DUP]|get D|get D|get D].
Defined.
End ArithmeticFusedSpineDuplicate.
Print Assumptions ArithmeticFusedSpineDuplicate.exported.
Print Assumptions ArithmeticFusedSpineDuplicate.original.
