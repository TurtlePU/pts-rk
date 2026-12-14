(** A replacement can be retained in the same observer after appending a
    substitution image and shifting its source. An independent model verifies
    insertion. Rank-zero downward replay returns the result to the observer
    that already holds the old environment. This works for nonidentity images. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticAdditionCancellation ArithmeticCallBounds ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticHereditaryCarrier ArithmeticHereditaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormalOperations
 ArithmeticHereditaryNaturalitySetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironmentRoots ArithmeticWorkerConstructionSetup
 ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionOperations ArithmeticInputReplacementSyntax ArithmeticInputReplacement
 ArithmeticEnvironmentInsertionProgram ArithmeticEnvironmentInsertionLift ArithmeticEnvironmentInvariantConstructors ArithmeticNormalEnvironmentBounds
 ArithmeticTypedDestinationCarriers ArithmeticJointStructuralCases ArithmeticUniformRawReplacement ArithmeticFusedZeroReentry ArithmeticBinaryConstructors.
Module ArithmeticFusedSpineExtension.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation aux:=ArithmeticWorkerConstructionSetup.transport.
Local Abbreviation csize P:= (ArithmeticHereditaryNaturalitySetup.completion_bound (aux P)).
Local Abbreviation Ext:=(binary GExtend).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition temporary G P r n k E u t v s (M:derives G (ArithmeticWorkerConstructionSetup.conditions P))
 (old:derives G (replaced (src P) r n E t v)) (SE:derives G (scoped (src P) n (Succ k) (Ext E u)))
 (SH:derives G (ArithmeticWorkerConstructionSyntax.shifted P Zero t s)) (BS:derives G (Le s (ArithmeticWorkerConstructionSyntax.range_bound P))):
 derives G (ArithmeticInputReplacementSyntax.target_call P r n (Ext E u) s v).
Proof.
 pose proof (renaming _ _ Datatypes.S M) as PM;rewrite ArithmeticWorkerConstructionSetup.conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S old) as PO;rewrite replaced_rename in PO.
 pose proof (renaming _ _ Datatypes.S SE) as PE;rewrite scoped_rename,ArithmeticBinaryConstructors.binary_rename in PE.
 pose proof (renaming _ _ Datatypes.S SH) as PS;rewrite ArithmeticWorkerConstructionSyntax.shifted_rename in PS.
 pose proof (renaming _ _ Datatypes.S BS) as PB;cbn [rename_formula] in PB;rewrite ArithmeticWorkerConstructionSyntax.range_bound_rename in PB.
 pose (d:=ArithmeticInputReplacementSyntax.insertion_bound P).
 eapply ex_elim;[exact (ArithmeticEnvironmentInsertionProgram.exists_model G d (Succ d))|];unfold shift_formula;rewrite ArithmeticInputReplacementSyntax.target_call_rename,
 ArithmeticBinaryConstructors.binary_rename.
 pose (J:=ArithmeticWorkerConstructionSetup.rename_parameters Datatypes.S P).
 match goal with |-derives ?K _=>assert (MX:derives K (ArithmeticInputReplacementSyntax.conditions J (Var 0))) by
 (apply and_intro;[apply under;exact PM|eapply and_right;apply here]);
 assert (root:derives K (ArithmeticWorkerConstructionSyntax.rooted J (shift_term n) (Ext (shift_term E) (shift_term u)))) by
 (eapply ArithmeticTypedEnvironmentRoots.seed;[apply under;exact PM|apply under;exact PE]) end.
 eapply ArithmeticInputReplacement.construct;[exact MX|apply under;exact PO|apply zero|exact root| |apply under;exact PS|apply under;exact PB].
 eapply ArithmeticEnvironmentInsertionLift.at_zero;[exact (ArithmeticInputReplacementSyntax.insert_model _ _ _ MX)|apply reflexive|
 eapply ArithmeticWorkerConstructionOperations.state_bound;[apply under;exact PM|exact root]].
Defined.
Definition support P N m:=And (ArithmeticWorkerConstructionSetup.conditions P) (And (conditions N)
 (And (ArithmeticFusedZeroReentry.reserve (src P) m) (And (Le (ArithmeticUniformRawReplacement.data_limit m) (worker_bound (src P)))
 (And (Le m (ArithmeticWorkerConstructionSyntax.range_bound P)) (And (Le (ArithmeticWorkerConstructionSetup.destination_bound P) (worker_bound N))
 (And (Le (csize P) (syntax_bound N)) (And (Le (normal_bound (src P)) (normal_bound N))
 (Le (entry_bound (src P)) (entry_bound N))))))))).
Definition state K n k E:=And (scoped K n k E) (ArithmeticHereditaryNormalSyntax.environment K n E).
Definition extend G K n k E u (MK:derives G (conditions K)) (O:derives G (state K n k E))
 (S:derives G (ArithmeticCheckerFacts.fact (syntax_table K) (Succ (syntax_bound K)) Scope [n;u]))
 (U:derives G (normal K n u)) (H:derives G (Le (query EnvScope [n;Succ k;Ext E u]) (worker_bound K))):
 derives G (state K n (Succ k) (Ext E u)).
Proof.
 assert (BF:derives G (Le (Ext E u) (worker_bound K))) by exact (ArithmeticHereditaryNormalOperations.root_field _ K EnvScope [n;Succ k;Ext E u] 2 H).
 assert (BN:derives G (Le n (worker_bound K))) by exact (ArithmeticHereditaryNormalOperations.root_field _ K EnvScope [n;Succ k;Ext E u] 0 H).
 apply and_intro.
 - eapply ArithmeticHereditaryConstructors.scope_extension;[exact (worker_model _ _ MK)|get O|exact S|exact H].
 - eapply ArithmeticEnvironmentInvariantConstructors.extension;[exact (entry_model _ _ MK)|get O|exact U|].
   eapply ArithmeticNormalEnvironmentBounds.invariant_head;[exact (capacities _ _ MK)| |exact BF].
   apply successor_right;eapply transitive;[exact BN|apply ArithmeticAdditionCancellation.extend_right].
Defined.
Definition local G P N m n k E u t v s (F:derives G (support P N m)) (O:derives G (state (src P) n k E))
 (old:derives G (replaced (src P) Zero n E t v)) (SH:derives G (ArithmeticCheckerFacts.fact (syntax_table (src P)) (Succ (syntax_bound (src P))) Shift [Zero;t;s]))
 (US:derives G (ArithmeticCheckerFacts.fact (syntax_table (src P)) (Succ (syntax_bound (src P))) Scope [n;u])) (UN:derives G (normal (src P) n u))
 (SS:derives G (ArithmeticCheckerFacts.fact (syntax_table (src P)) (Succ (syntax_bound (src P))) Scope [Succ k;s]))
 (BN:derives G (Le n m)) (BK:derives G (Le (Succ k) m)) (BE:derives G (Le (Ext E u) m)) (BS:derives G (Le s m)):
 derives G (And (state (src P) n (Succ k) (Ext E u)) (replaced (src P) Zero n (Ext E u) s v)).
Proof.
 pose (K:=src P).
 assert (MP:derives G (ArithmeticWorkerConstructionSetup.conditions P)) by (get F).
 pose proof (ArithmeticWorkerConstructionSetup.source_conditions _ _ MP) as MK.
 assert (MN:derives G (conditions N)) by (get F).
 pose proof (ArithmeticHereditaryNaturalitySetup.completion_model G (aux P) (ArithmeticWorkerConstructionSetup.transport_conditions _ _ MP)) as CM.
 assert (KC:derives G (Le (syntax_bound K) (csize P))) by (eapply transitive;[exact (ArithmeticWorkerConstructionSetup.source_syntax_include _ _ MP)|exact (ArithmeticWorkerConstructionOperations.completion_include _ _ MP)]).
 assert (CS:derives G (Le (syntax_bound K) (syntax_bound N))) by (eapply transitive;[exact KC|get F]).
 assert (CW:derives G (Le (worker_bound K) (worker_bound N))) by
 (eapply transitive;[exact (ArithmeticWorkerConstructionOperations.source_worker_cover _ _ MP)|eapply transitive;[exact (ArithmeticWorkerConstructionSetup.destination_cover _ _ MP)|get F]]).
 pose proof (extend G K n k E u MK O US UN ltac:(eapply transitive;[exact (ArithmeticUniformRawReplacement.environment_bound _ _ _ _ _ BN BK BE)|get F])) as EC.
 apply and_intro;[exact EC|].
 assert (A:derives G (ArithmeticInputReplacementSyntax.target_call P Zero n (Ext E u) s v)).
 { eapply temporary;[exact MP|exact old|get EC| |eapply transitive;[exact BS|get F]].
   eapply ArithmeticModelCarrier.original_fact;[exact KC|exact (original_model _ _ MK)|exact CM|exact SH]. }
 assert (R:derives G (replaced N Zero n (Ext E u) s v)).
 { eapply (ArithmeticHereditaryCarrier.two_model_fact G (ArithmeticWorkerConstructionSetup.destination_bound P) (worker_bound N) (csize P) (syntax_bound N) (ArithmeticHereditaryNaturalitySetup.completion_table (aux P)) (syntax_table N) (ArithmeticWorkerConstructionSetup.destination_table P) (worker_table N) Replace [Zero;n;Ext E u;s;v]);[get F|get F|exact CM|exact (original_model _ _ MN)|exact (ArithmeticWorkerConstructionSetup.destination_model _ _ MP)|exact (worker_model _ _ MN)|exact A]. }
 eapply (ArithmeticFusedZeroReentry.recover G N K m n (Succ k) (Ext E u) s v);apply and_intro;[exact MN|apply and_intro;[exact MK|apply and_intro]].
 - apply and_intro;[exact (original_model _ _ MN)|apply and_intro;[exact (worker_model _ _ MN)|apply and_intro]].
   + eapply (ArithmeticTypedDestinationCarriers.worker _ K N EnvScope);[exact MK|exact MN|exact CS|exact CW|get EC].
   + apply and_intro;[eapply ArithmeticJointStructuralCases.original_fact;[exact MK|exact MN|exact CS|exact SS]|].
     repeat apply and_intro;assumption.
 - apply and_intro;[exact R|apply and_intro].
   + eapply ArithmeticTypedDestinationCarriers.normal_environment;[exact MK|exact MN|exact CS|get F|get F|get EC].
   + apply and_intro;[get F|apply and_intro;assumption].
Defined.
End ArithmeticFusedSpineExtension.
Print Assumptions ArithmeticFusedSpineExtension.local.
