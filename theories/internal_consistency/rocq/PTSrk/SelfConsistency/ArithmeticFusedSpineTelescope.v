(** Extend the typed substitution for an original telescope in the same
    earlier observer. Both old and fresh lookup types include the original
    de Bruijn shift. No auxiliary typing certificate is rebuilt in the larger
    insertion model. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticJointEnvironment ArithmeticJointStructuralCases ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticCallSyntax ArithmeticScopeCarrier
 ArithmeticLookupScope ArithmeticLookupViews ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticHereditaryNaturalitySetup
 ArithmeticFusedCompactVariableOrigin ArithmeticFusedRetainedLambda ArithmeticFusedSpineImages ArithmeticFusedSpineExtension
 ArithmeticFusedZeroReentry ArithmeticUniformRawReplacement ArithmeticFusedMixedTelescope.
Module ArithmeticFusedSpineTelescope.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation Ext:=(binary GExtend).
Definition get_limit m:=query EnvGet [m;m;m].
Definition scope K n u:=ArithmeticCheckerFacts.fact (syntax_table K) (Succ (syntax_bound K)) Scope [n;u].
Definition context O k C:=ArithmeticCheckerFacts.fact (syntax_table O) (Succ (syntax_bound O)) Context [k;C].
Definition shift K t s:=ArithmeticCheckerFacts.fact (syntax_table K) (Succ (syntax_bound K)) Shift [Zero;t;s].
Definition inputs O P N m k C n D E A u X:=let K:=src P in
 And (ArithmeticFusedSpineExtension.support P N m) (And (conditions O)
 (And (Le (syntax_bound O) m) (And (Le (ArithmeticScopeCarrier.scope_limit (syntax_bound O)) (syntax_bound K))
 (And (Le (get_limit m) (worker_bound K)) (And (Le n m) (And (Le (Succ k) m) (And (Le (Ext E u) m) (And (Le X m)
 (And (ArithmeticJointEnvironment.environment O K K m Zero k C n D E) (And (ArithmeticFusedSpineImages.images K k E)
 (And (context O (Succ k) (Ext C A)) (And (scope K n u) (And (ArithmeticFusedCompactVariableOrigin.typed K n D u X)
 (And (Not (lambda u)) (replaced K Zero n E A X))))))))))))))).
Definition output O K m k C n D E A u i B:=ArithmeticJointEnvironment.witness O K K m Zero (Succ k) (Ext C A) n D (Ext E u) i B.
Lemma support_ren P N m g:rename_formula g (ArithmeticFusedSpineExtension.support P N m)=
 ArithmeticFusedSpineExtension.support (ArithmeticWorkerConstructionSetup.rename_parameters g P) (rename_parameters g N) (rename_term g m).
Proof. unfold ArithmeticFusedSpineExtension.support;cbn [rename_formula];rewrite ArithmeticWorkerConstructionSetup.conditions_rename,conditions_rename,
 ArithmeticFusedZeroReentry.reserve_rename,ArithmeticUniformRawReplacement.data_limit_rename;reflexivity. Qed.
Lemma inputs_ren O P N m k C n D E A u X g:rename_formula g (inputs O P N m k C n D E A u X)=inputs (rename_parameters g O)
 (ArithmeticWorkerConstructionSetup.rename_parameters g P) (rename_parameters g N) (rename_term g m) (rename_term g k) (rename_term g C) (rename_term g n)
 (rename_term g D) (rename_term g E) (rename_term g A) (rename_term g u) (rename_term g X).
Proof. unfold inputs,context,scope,Not;cbn [rename_formula];rewrite support_ren,conditions_rename,ArithmeticScopeCarrier.scope_limit_rename,
 ArithmeticJointEnvironment.environment_rename,ArithmeticFusedSpineImages.images_ren,!ArithmeticCheckerFacts.fact_rename,
 ArithmeticFusedCompactVariableOrigin.typed_ren,lambda_rename,replaced_rename,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma output_ren O K m k C n D E A u i B g:rename_formula g (output O K m k C n D E A u i B)=output (rename_parameters g O)
 (rename_parameters g K) (rename_term g m) (rename_term g k) (rename_term g C) (rename_term g n) (rename_term g D)
 (rename_term g E) (rename_term g A) (rename_term g u) (rename_term g i) (rename_term g B).
Proof. unfold output;rewrite ArithmeticJointEnvironment.witness_rename,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition worker G O P N m k C n D E A u X (H:derives G (inputs O P N m k C n D E A u X)):derives G (conditions (src P)).
Proof. exact (ArithmeticFusedMixedTelescope.worker G O P N (src P) m k C n D E A u X H). Defined.
Definition base_state G O P N m k C n D E A u X (H:derives G (inputs O P N m k C n D E A u X)):derives G (ArithmeticFusedSpineExtension.state (src P) n k E).
Proof. exact (ArithmeticFusedMixedTelescope.base_state G O P N (src P) m k C n D E A u X H). Defined.
Definition no_head G O P N m k C n D E A u X (H:derives G (inputs O P N m k C n D E A u X)):derives G (Not (lambda u)).
Proof. exact (ArithmeticFusedMixedTelescope.no_head G O P N (src P) m k C n D E A u X H). Defined.
Definition get_room G K m F i v (R:derives G (Le (get_limit m) (worker_bound K))) (B:derives G (Le F m)) (I:derives G (Le i m)) (V:derives G (Le v m)):
 derives G (Le (query EnvGet [F;i;v]) (worker_bound K)).
Proof. eapply transitive;[|exact R];unfold get_limit,query;apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact B|apply ArithmeticStructuralCallBounds.pair_monotone;[exact I|apply ArithmeticStructuralCallBounds.pair_monotone;[exact V|apply reflexive]]]. Defined.
Definition shifted G O P N m k C n D E A u X i B t v (H:derives G (inputs O P N m k C n D E A u X))
 (LK:derives G (lookup O (Ext C A) i B)) (SH:derives G (shift O t B)) (R:derives G (replaced (src P) Zero n E t v)):
 derives G (replaced (src P) Zero n (Ext E u) B v).
Proof. exact (ArithmeticFusedMixedTelescope.shifted G O P N (src P) m k C n D E A u X i B t v H LK SH R). Defined.
Definition zero_case G O P N m k C n D E A u X i B (H:derives G (inputs O P N m k C n D E A u X))
 (LK:derives G (lookup O (Ext C A) i B)) (IZ:derives G (Eq i Zero)) (SH:derives G (shift O A B)):derives G (output O (src P) m k C n D E A u i B).
Proof. exact (ArithmeticFusedMixedTelescope.zero_case G O P N (src P) m k C n D E A u X i B H LK IZ SH). Defined.
Definition successor_value G O P N m k C n D E A u X i B j T x V (H:derives G (inputs O P N m k C n D E A u X))
 (BI:derives G (Le (Succ j) k)) (II:derives G (Eq i (Succ j))) (LK:derives G (lookup O (Ext C A) i B))
 (SH:derives G (shift O T B)) (BX:derives G (Le x m)) (BV:derives G (Le V m))
 (J:derives G (ArithmeticJointEnvironment.value O (src P) (src P) Zero k C n D E j T x V)):derives G (output O (src P) m k C n D E A u i B).
Proof. exact (ArithmeticFusedMixedTelescope.successor_value G O P N (src P) m k C n D E A u X i B j T x V H BI II LK SH BX BV J). Defined.
Lemma shift_ren O t s g:rename_formula g (shift O t s)=shift (rename_parameters g O) (rename_term g t) (rename_term g s).
Proof. unfold shift;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Definition successor_case G O P N m k C n D E A u X i B j T (H:derives G (inputs O P N m k C n D E A u X))
 (BI:derives G (Le (Succ j) k)) (II:derives G (Eq i (Succ j))) (LK:derives G (lookup O (Ext C A) i B))
 (OLD:derives G (lookup O C j T)) (SH:derives G (shift O T B)):derives G (output O (src P) m k C n D E A u i B).
Proof. exact (ArithmeticFusedMixedTelescope.successor_case G O P N (src P) m k C n D E A u X i B j T H BI II LK OLD SH). Defined.
Definition entry G O P N m k C n D E A u X i B (H:derives G (inputs O P N m k C n D E A u X))
 (BI:derives G (Le (Succ i) (Succ k))) (LK:derives G (lookup O (Ext C A) i B)):derives G (output O (src P) m k C n D E A u i B).
Proof. exact (ArithmeticFusedMixedTelescope.entry G O P N (src P) m k C n D E A u X i B H BI LK). Defined.
Definition extended O K m k C n D E A u:=And (ArithmeticJointEnvironment.environment O K K m Zero (Succ k) (Ext C A) n D (Ext E u))
 (ArithmeticFusedSpineImages.images K (Succ k) (Ext E u)).
Definition append G O P N m k C n D E A u X (H:derives G (inputs O P N m k C n D E A u X)):
 derives G (extended O (src P) m k C n D E A u).
Proof. exact (ArithmeticFusedMixedTelescope.append G O P N (src P) m k C n D E A u X H). Defined.
End ArithmeticFusedSpineTelescope.
Print Assumptions ArithmeticFusedSpineTelescope.append.
