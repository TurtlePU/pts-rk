(** A product, a sort, or an unselected variable in the original
    substituted position has a neutral terminal digit at every grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedBinders ArithmeticReadbackParallelAtomic ArithmeticReadbackParallelLeaves
 ArithmeticTypedSourceParallelContractum ArithmeticProductResidualHistories ArithmeticNeutralApplicationResiduals ArithmeticNormalHistorySyntax ArithmeticLambdaWorkerProfile
 ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticOperationLeaves ArithmeticRankedSubstitutionVariable ArithmeticFusedHigherSelectedLeaf ArithmeticSourceModelWitnesses.
Module ArithmeticGuardedRigidHistory.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term. Local Abbreviation ni:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation next0:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation rigid:=ArithmeticFusedHigherSelectedLeaf.rigid. Local Abbreviation leaf:=ArithmeticReadbackParallelLeaves.leaf. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let b:=constr:(and_right _ _ _ H) in get b].
Local Ltac ren_not:=unfold Not;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename.
Theorem product G p n t A B x u r L (F:derives G (frame p))(E:derives G (Eq t(binary TPi A B)))(H:derives G (next0 p n t x L r u)):derives G (Not(ni u)).
Proof.
 eapply ArithmeticProductResidualHistories.next;[exact F|exact E|exact H|].
 intros J g q lift d e a b h l m fr branch;ren_not.
 eapply ArithmeticReadbackParallelAtomic.head_by_equality;[|exact (ArithmeticTypedBinders.product_not_lambda J a b)].
 do 3 eapply and_right in branch;eapply and_left;exact branch.
Qed.
Definition pinned G p n t u r L variable a (F:derives G (frame p))(H:derives G (hist (p 0)(p 5)n t u r L))(E:derives G (Eq t(leaf variable a))):derives G (Not(ni u)).
Proof.
 assert (fixed:derives G (hist (p 0)(p 5)n (leaf variable a) u r L)).
 { apply and_intro;[get H|apply and_intro;[get H|apply and_intro;[get H|apply and_intro;[|get H]]]].
   eapply ArithmeticLambdaWorkerProfile.digit_value;[exact E|eapply ArithmeticNormalHistorySyntax.last;exact H]. }
 eapply ArithmeticReadbackParallelAtomic.head_by_equality;[|exact (ArithmeticReadbackParallelAtomic.leaf_head G variable a)].
 eapply (ArithmeticReadbackParallelLeaves.digit G p n variable a u r L Zero u);[exact F|exact fixed|apply zero|eapply ArithmeticNormalHistorySyntax.initial;exact H].
Qed.
Theorem atom G p n t x u r L variable a (F:derives G (frame p))(E:derives G (Eq t(leaf variable a)))(neq:derives G (rigid variable a))(H:derives G (next0 p n t x L r u)):derives G (Not(ni u)).
Proof.
 eapply ArithmeticNeutralApplicationResiduals.open_row;[exact H|];intros J g y table m row;ren_not.
 pose proof (m _ F) as fr;rewrite frame_rename in fr.
 pose proof (m _ E) as eq;cbn [rename_formula] in eq;rewrite ArithmeticReadbackParallelLeaves.leaf_rename in eq.
 assert (raw:derives J (fact (rn g(p 1))(Succ(rn g(p 2))) Substitute [Zero;rn g x;leaf variable (rn g a);y])).
 { eapply ArithmeticFactTransport.transport;[|eapply and_left;exact row];repeat first [split|apply eq_reflexivity|exact eq|exact tt]. }
 destruct variable.
 - eapply ArithmeticRankedSubstitutionVariable.view;[exact (and_left _ _ _ fr)|exact raw| |].
   + intros K h b more eqv;ren_not. pose proof (more _ fr) as ff;rewrite frame_rename in ff.
     pose proof (more _ (and_right _ _ _ row)) as path;rewrite ArithmeticNormalHistorySyntax.history_rename in path.
     eapply (pinned K (ren h (ren g p)) _ _ _ _ _ true b ff path eqv).
   + intros K h more num eqv;apply false_elim;eapply imp_elim;[exact (more _ (m _ neq))|].
     pose proof (more _ (and_left _ _ _ fr)) as model0;rewrite model_rename in model0;eapply ArithmeticFusedHigherSelectedLeaf.zero_code;[exact model0|exact num].
 - eapply (pinned J (ren g p) _ _ _ _ _ false (rn g a) fr (and_right _ _ _ row)).
   eapply ArithmeticOperationLeaves.substitution_sort_value;[exact (and_left _ _ _ fr)|exact raw].
Qed.
End ArithmeticGuardedRigidHistory.
Print Assumptions ArithmeticGuardedRigidHistory.product.
Print Assumptions ArithmeticGuardedRigidHistory.atom.
