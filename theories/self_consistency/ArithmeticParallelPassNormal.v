(** The Normal shortcut exposes structural child observations without
    extending either pass table or its normal-form table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticTreeDeductions
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalAtomicView ArithmeticNormalViews ArithmeticNormalInversion ArithmeticFactTransport
 ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors ArithmeticReadbackNodeCases ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticFusedZeroFrameWitnesses ArithmeticWorkerBodyParallelProgram ArithmeticParallelPassObservation ArithmeticArgumentPruning.
Module ArithmeticParallelPassNormal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Definition children G p q n a b (M:derives G (frame p)) (N:derives G (fixed p n (binary (tag q) a b))):
 derives G (ArithmeticNormalViews.children q (p 3) (Succ (p 4)) n a b).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ M)) as m.
 eapply ArithmeticNormalViews.node_children;[exact m|].
 eapply or_elim;[exact N| |].
 - destruct q;[eapply ArithmeticNormalAtomicView.normal_atomic|apply here|eapply ArithmeticNormalAtomicView.normal_atomic];
   first [discriminate|apply under;exact m|apply here].
 - destruct q;[apply here|apply false_elim;eapply ArithmeticNormalInversion.atomic_no_lambda;[apply under;exact m|apply here]|apply here].
Defined.
Definition first G p q n a b (M:derives G (frame p)) (N:derives G (fixed p n (binary (tag q) a b))):derives G (fixed p n a).
Proof. pose proof (and_left _ _ _ (children G p q n a b M N)) as A;destruct q;[apply or_left|apply or_left|apply or_right];exact A. Defined.
Definition second G p q n a b (M:derives G (frame p)) (N:derives G (fixed p n (binary (tag q) a b))):derives G (fixed p (next q n) b).
Proof. apply or_left;exact (and_right _ _ _ (children G p q n a b M N)). Defined.
Definition identity G p n t (N:derives G (fixed p n t)):derives G (obs p n t t).
Proof. apply or_left,and_intro;[exact N|apply eq_reflexivity]. Defined.
Definition node_neutral G p n f u (M:derives G (frame p)) (N:derives G (fixed p n (binary TApp f u))):
 derives G (Not (ArithmeticTypedEnvironmentSyntax.lambda f)).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ M)) as m.
 pose proof (and_left _ _ _ (children G p AppNode n f u M N)) as F.
 change (derives G (plain p true n f)) in F.
 apply imp_intro.
 pose proof (push 2 f (ArithmeticTypedEnvironmentSyntax.lambda f::G) _ (under _ _ _ m)) as mm.
 unfold raise in mm;rewrite ArithmeticNormalizedFacts.model_rename in mm.
 pose proof (push 2 f (ArithmeticTypedEnvironmentSyntax.lambda f::G) _ (under _ _ _ F)) as ff.
 unfold raise in ff;rewrite plain_rename in ff.
 eapply (eliminate 2 f);[|apply here];unfold raise;cbn [rename_formula].
 eapply (ArithmeticNormalInversion.atomic_no_lambda _ _ _ _ _ _ (up 2 n) (Var 1) (Var 0));[apply under;exact mm|].
 eapply ArithmeticFactTransport.transport;[|apply under;exact ff];split;[apply eq_reflexivity|split;[apply here|exact tt]].
Defined.
Definition rigid_neutral G shape a b:derives G (Not (ArithmeticTypedEnvironmentSyntax.lambda (ArithmeticWorkerBodyParallelProgram.rigid shape a b))).
Proof.
 apply imp_intro;eapply (eliminate 2 _);[|apply here].
 unfold raise;cbn [rename_formula].
 match goal with |-derives (?X::?K) _=>pose proof (here K X) as H end.
 unfold ArithmeticTypedEnvironmentSyntax.lambda_point,up in H;destruct shape;
 cbn [ArithmeticWorkerBodyParallelProgram.rigid] in H;
 first [rewrite ArithmeticArgumentPruning.unary_rename in H|rewrite binary_rename in H];
 first [eapply (ArithmeticTreeDeductions.unary_distinct _ TSort TLam);[discriminate|exact H]
 |eapply (ArithmeticTreeDeductions.unary_distinct _ TVar TLam);[discriminate|exact H]
 |eapply (ArithmeticTreeDeductions.unary_distinct _ TPi TLam);[discriminate|exact H]
 |eapply (ArithmeticTreeDeductions.unary_distinct _ TApp TLam);[discriminate|exact H]].
Defined.
End ArithmeticParallelPassNormal.
Print Assumptions ArithmeticParallelPassNormal.children.
Print Assumptions ArithmeticParallelPassNormal.node_neutral.
