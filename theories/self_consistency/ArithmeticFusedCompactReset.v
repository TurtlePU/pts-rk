(** The compact function's own graded typing pays for the generated call.
    Its hidden product grades can differ from those of the original application.
    The rank-zero computation returns the same subject and codomain required by
    the dependent application, regardless of the witnesses used for the reset. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDomainDeductions
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedSingleSetup ArithmeticTypedLiftSetup ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticFusedWorkerStep ArithmeticFusedBetaReset ArithmeticFusedRankOneBeta ArithmeticFusedRankOneDependentApplication
 ArithmeticFusedCompactVariableOrigin ArithmeticWorkerBodyParallelResetGrade ArithmeticTypedProductGrades ArithmeticFusedZeroHead.
Module ArithmeticFusedCompactReset.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax.
Local Abbreviation src:=ArithmeticTypedSingleSetup.source.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation Lam:=(binary TLam).
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation Sort:=(unary TSort).
Definition inputs S N n D ann t X C U:=And (ArithmeticTypedSingleSetup.conditions S) (And (conditions N)
 (And (ArithmeticFusedRankOneBeta.room (ArithmeticTypedSingleSetup.new_source S) (ArithmeticTypedSingleSetup.target S) N n D ann t X C U)
 (And (normal (src S) n ann) (ArithmeticFusedCompactVariableOrigin.typed (src S) n D U X)))).
Lemma inputs_ren S N n D ann t X C U g:rename_formula g (inputs S N n D ann t X C U)=inputs (ArithmeticTypedSingleSetup.rename_parameters g S)
 (rename_parameters g N) (rename_term g n) (rename_term g D) (rename_term g ann) (rename_term g t) (rename_term g X)
 (rename_term g C) (rename_term g U).
Proof. unfold inputs;cbn [rename_formula];rewrite ArithmeticTypedSingleSetup.conditions_rename,conditions_rename,ArithmeticFusedRankOneBeta.room_ren,
 normal_rename,ArithmeticFusedCompactVariableOrigin.typed_ren;reflexivity. Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition fields G S N n D ann t X C U C' a j b k (H:derives G (inputs S N n D ann t X C U))
 (P:derives G (ArithmeticWorkerBodyParallelResetGrade.fields (src S) n D ann t (Pi X C) (Succ Zero) C' a j b k)):
 derives G (ArithmeticFusedWorkerStep.completed N (ArithmeticFusedRankOneBeta.output n t C U) Zero n D ann t C U).
Proof.
 assert (MS:derives G (ArithmeticTypedSingleSetup.conditions S)) by (get H).
 assert (EA:derives G (Eq ann X)) by (apply symmetry;eapply ArithmeticBinaryConstructors.binary_first;get P).
 assert (EC:derives G (Eq C' C)) by (apply symmetry;eapply ArithmeticBinaryConstructors.binary_second;get P).
 assert (B:derives G (ArithmeticTypedProductGrades.bounds j k (Succ Zero))) by (get P).
 assert (BJ:derives G (Le j Zero)) by (eapply ArithmeticDiscreteOrder.reflects;eapply and_left;exact B).
 assert (TD:derives G (typing (src S) n D X (Sort a))).
 { eapply ArithmeticFactTransport.transport;[|exact (ltac:(get P):derives G (typing (src S) n D ann (Sort a)))].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EA|split;[apply eq_reflexivity|exact tt]]]]. }
 assert (ND:derives G (normal (src S) n X)).
 { eapply ArithmeticFactTransport.transport;[|exact (ltac:(get H):derives G (normal (src S) n ann))].
   split;[apply eq_reflexivity|split;[exact EA|exact tt]]. }
 assert (TY:derives G (typing (src S) (Succ n) (Ext D X) t C)).
 { eapply ArithmeticFactTransport.transport;[|exact (ltac:(get P):derives G (typing (src S) (Succ n) (Ext D ann) t C'))].
   split;[apply eq_reflexivity|split;[apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|exact EA]|split;[apply eq_reflexivity|split;[exact EC|exact tt]]]]. }
 eapply (ArithmeticFusedRankOneBeta.reset G S N n D ann t X C U j k);[exact MS|get H|get H|get H|].
 apply and_intro;[exact BJ|apply and_intro;[eapply and_right;exact B|apply and_intro;[exact EA|apply and_intro]]].
 - exact (ArithmeticFusedBetaReset.source_fact G S ArithmeticNormalizedProgram.Typing [Succ n;Ext D X;t;C] MS TY).
 - apply and_intro;[eapply (ArithmeticFusedBetaReset.source_fact _ S ArithmeticNormalizedProgram.Normal [Succ n;t]);[exact MS|get P]|].
   eapply (ArithmeticFusedBetaReset.construct G S Zero n D X U a j);[exact MS|exact TD|exact ND|get H|get H|get P|exact BJ|apply zero].
Defined.
Definition exposed G S N n D ann t X C U (H:derives G (inputs S N n D ann t X C U))
 (P:derives G (ArithmeticWorkerBodyParallelResetGrade.exposed (src S) n D ann t (Pi X C) (Succ Zero))):
 derives G (ArithmeticFusedWorkerStep.completed N (ArithmeticFusedRankOneBeta.output n t C U) Zero n D ann t C U).
Proof.
 pose (L:=normal_bound (src S)). pose proof (push 5 L G _ H) as PH;unfold raise in PH;rewrite inputs_ren in PH.
 eapply (eliminate 5 L);[|exact P];unfold raise;rewrite ArithmeticFusedWorkerStep.completed_rename,ArithmeticFusedRankOneBeta.output_ren.
 eapply (fields _ (ArithmeticTypedSingleSetup.up_parameters 5 S) (up_parameters 5 N) (up 5 n) (up 5 D) (up 5 ann) (up 5 t)
 (up 5 X) (up 5 C) (up 5 U) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply under;exact PH|].
 apply here.
Defined.
End ArithmeticFusedCompactReset.
Print Assumptions ArithmeticFusedCompactReset.exposed.
