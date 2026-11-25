(** The physical singleton supplies the identity, push and scope rows for
    its exact extended environment, and normality of the inserted value. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticRelativeModelCarrier
 ArithmeticNormalizedProgram ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticIdentityReplaceSetup ArithmeticTypedSingleSetup ArithmeticTypedSingleFrame ArithmeticTypedSingleOperations
 ArithmeticTypedSingleRoot ArithmeticTypedLiftSetup ArithmeticWorkerConstructionSetup ArithmeticBinaryConstructors.
Module ArithmeticFusedOuterPassSingleFrame.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation one:=(Succ Zero). Local Abbreviation ext:=(binary GExtend).
Definition work P op xs:=ArithmeticHereditaryFacts.fact (worker_table P) (Succ (worker_bound P)) op xs.
Definition scoped P n t:=fact (syntax_table P) (Succ (syntax_bound P)) Scope [n;t].
Definition seed P n I U t:=And (conditions P) (And (work P ArithmeticHereditaryProgram.Identity [n;I])
 (And (work P ArithmeticHereditaryProgram.Push [Zero;n;U;ext I U]) (And (work P ArithmeticHereditaryProgram.EnvScope [n;Succ n;ext I U])
 (And (scoped P (Succ n) t) (ArithmeticHereditaryNormalSyntax.normal P n U))))).
Lemma seed_ren P n I U t f:rename_formula f (seed P n I U t)=seed (rename_parameters f P) (rn f n)(rn f I)(rn f U)(rn f t).
Proof. unfold seed,work,scoped;cbn [rename_formula];rewrite conditions_rename,!ArithmeticHereditaryFacts.fact_rename,fact_rename,ArithmeticHereditaryNormalSyntax.normal_rename;
 cbn [map rename_term];rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition physical G H n D A U a av I t T (mh:derives G (ArithmeticTypedSingleSetup.conditions H))
 (fr:derives G (ArithmeticTypedSingleFrame.frame H one n D A U a av I))
 (ty:derives G (ArithmeticTypedEnvironmentSyntax.typing (ArithmeticTypedSingleSetup.source H) (Succ n) (ext D A) t T)):
 derives G (seed (ArithmeticTypedSingleSetup.worker_source H) n I U t).
Proof.
 pose (setup:=ArithmeticTypedSingleSetup.lift_setup H). pose (P:=ArithmeticTypedSingleSetup.worker_source H).
 pose (O0:=ArithmeticTypedSingleSetup.source H). pose (id0:=ArithmeticTypedSingleSetup.identity H).
 pose (ms:=ArithmeticTypedSingleSetup.models _ _ mh). pose (mw:=ArithmeticTypedLiftSetup.worker_model _ _ ms).
 pose (mp:=ArithmeticWorkerConstructionSetup.source_conditions _ _ mw). pose (mi:=ArithmeticTypedSingleSetup.identity_model _ _ mh).
 pose (id:=ArithmeticTypedSingleFrame.identity_value _ _ _ _ _ _ _ _ _ _ fr).
 pose (idrow:=ArithmeticTypedSingleRoot.source_fact G (ArithmeticTypedSingleSetup.worker H) id0 ArithmeticHereditaryProgram.Identity [n;I]
   mw mi (ArithmeticTypedSingleSetup.identity_syntax_cover _ _ mh) (ArithmeticTypedSingleSetup.single_cover _ _ mh) id).
 pose (root:=ArithmeticTypedSingleFrame.root_scope _ _ _ _ _ _ _ _ _ _ mh fr).
 pose (sc:=ArithmeticTypedSingleOperations.source_scope _ _ _ _ _ _ mh ty).
 pose (nu:=ArithmeticTypedSingleFrame.value_normal _ _ _ _ _ _ _ _ _ _ fr).
 pose (mo:=ArithmeticTypedLiftSetup.source_model _ _ ms).
 apply and_intro;[exact mp|apply and_intro;[exact idrow|apply and_intro;[exact (and_left _ _ _ root)|apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ root))|apply and_intro]]]].
 - exact (ArithmeticModelCarrier.original_fact _ _ _ _ _ Scope [Succ n;t] (ArithmeticTypedSingleSetup.identity_syntax_cover _ _ mh)
   (ArithmeticIdentityReplaceSetup.original_model _ _ mi) (original_model _ _ mp) sc).
 - eapply (ArithmeticRelativeModelCarrier.two_model_fact _ _ _ _ _ _ _ _ _ ArithmeticNormalizedProgram.Normal [n;U]);[| |exact (original_model _ _ mo)|
 exact (original_model _ _ mp)|exact (normal_model _ _ mo)|exact (normal_model _ _ mp)|exact nu].
   + exact (transitive _ _ _ _ (ArithmeticTypedSingleSetup.source_normal_cover _ _ mh) (ArithmeticTypedSingleSetup.identity_normal_cover _ _ mh)).
   + exact (transitive _ _ _ _ (ArithmeticTypedSingleOperations.source_identity_cover _ _ mh) (ArithmeticTypedSingleSetup.identity_syntax_cover _ _ mh)).
Defined.
End ArithmeticFusedOuterPassSingleFrame.
Print Assumptions ArithmeticFusedOuterPassSingleFrame.physical.
