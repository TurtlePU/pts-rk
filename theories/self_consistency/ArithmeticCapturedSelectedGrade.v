(** A generated immediate beta contraction recovers the selected function declaration, its weakening, and its strictly decreasing stamped domain rank. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticSubstitutionBinaryConstructors ArithmeticSubstitutionNodeView
 ArithmeticCapturedBinderRead ArithmeticCapturedBetaEndpoint ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticDomainSyntax ArithmeticCallBounds ArithmeticPairDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticScopeConstructors ArithmeticTypedEnvironmentSyntax ArithmeticTypedHeadCases ArithmeticRankedSubstitutionVariable ArithmeticCopiedLambdaOrigin ArithmeticOperationLeaves ArithmeticTreeDeductions ArithmeticNeutralTraceSteps.
From PTSrk.SelfConsistency Require Import ArithmeticCapturedSelectedHead ArithmeticCapturedLowerEntry ArithmeticSourceBinderOffsets ArithmeticSourceLambdaGrades ArithmeticSelectedVariableClassifier.
Module ArithmeticCapturedSelectedGrade.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation app:=(binary TApp).
Local Abbreviation sub Q k a b x:=(fact (syntax_table Q)(Succ(syntax_bound Q)) Substitute [k;a;b;x]).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation var:=(unary TVar).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation is_lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation sat:=ArithmeticCopiedLambdaOrigin.selected.
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation input:=ArithmeticSourceBinderOffsets.input.
Local Abbreviation grades:=ArithmeticSourceLambdaGrades.evidence.
Local Abbreviation raw Q op xs:=(fact (syntax_table Q)(Succ(syntax_bound Q)) op xs).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Definition ready G Q s b x h y j (R:derives G (row Q s b x h y j)):derives G (input Q (s 0)(s 1)(s 2)(s 3)(s 7)(s 8)).
Proof. unfold input;apply and_intro;[get R|apply and_intro;get R]. Qed.
Definition descend G Q s F T A body X:=forall J f name,move G J f->derives J (Eq (rn f F)(var name))->
 derives J (raw (rename_parameters f Q) Natural [name;Zero])->derives J (raw (rename_parameters f Q) Shift [Zero;rn f(s 3);rn f T])->
 derives J (Eq (rn f(s 2))(lam (rn f A)(rn f body)))->
 grades J (rename_parameters f Q)(rn f(s 0))(rn f(s 1))(rn f(s 3))(rn f(s 7))(rn f(s 8))(rn f A)(rn f body)(rename_formula f X).
Theorem at_row G Q s b x h y j F T A body X (M:derives G (conditions Q))(R:derives G (row Q s b x h y j))
 (T0:derives G (ty Q (Succ(s 0))(xt(s 1)(s 3)) F T))(H:derives G (Not (is_lambda F)))
 (S:derives G (sub Q Zero (s 2) F (lam A body)))(next:descend G Q s F T A body X):derives G X.
Proof.
 eapply (ArithmeticCapturedSelectedHead.selected G Q (Succ(s 0))(xt(s 1)(s 3)) F T Zero (s 2) A body X M T0 H S).
 intros J f name m ev nv lamv;pose proof (m _ M) as mq;rewrite conditions_rename in mq.
 pose proof (m _ (ready _ _ _ _ _ _ _ _ R)) as rq;rewrite ArithmeticSourceBinderOffsets.input_ren in rq.
 pose proof (m _ T0) as tf;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in tf.
 assert (tvar:derives J (ty (rename_parameters f Q)(Succ(rn f(s 0)))(xt(rn f(s 1))(rn f(s 3)))(var name)(rn f T))) by (eapply ArithmeticFactTransport.transport;[|exact tf];eqs).
 pose proof (ArithmeticSelectedVariableClassifier.variable_shift J (rename_parameters f Q)(rn f(s 0))(rn f(s 1))(rn f(s 3)) name (rn f T) mq nv tvar) as shift.
 exact (ArithmeticSourceLambdaGrades.supply J (rename_parameters f Q)(rn f(s 0))(rn f(s 1))(rn f(s 2))(rn f(s 3))(rn f(s 7))(rn f(s 8))(rn f A)(rn f body) (rename_formula f X) mq rq lamv (next J f name m ev nv shift lamv)).
Qed.
End ArithmeticCapturedSelectedGrade.
Print Assumptions ArithmeticCapturedSelectedGrade.at_row.
