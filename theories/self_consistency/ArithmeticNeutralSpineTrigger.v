(** A normal read returning a lambda either started at a lambda or started with a genuine weak-head contraction in the same table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeDeductions ArithmeticReadbackConstructors ArithmeticDiscreteOrder ArithmeticStructuralCallBounds ArithmeticCallBounds ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedInversion ArithmeticHereditaryNormalSetup
 ArithmeticRelativeHornCases ArithmeticRelativeHornActions ArithmeticRelativeHornArguments ArithmeticReadbackNodeCases ArithmeticReadbackLambdaCases ArithmeticReadbackFunctionSyntax ArithmeticRigidReadback
 ArithmeticCapturedBetaEndpoint ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallCongruence ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticDomainSyntax ArithmeticTypedSourcePackets.
From PTSrk.SelfConsistency Require Import ArithmeticRelativeArgumentPruning.
Module ArithmeticNeutralSpineTrigger.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.
Local Abbreviation rn:=rename_term.
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation range Q:=(Succ(normal_bound Q)).
Local Abbreviation dim Q:=(Succ(syntax_bound Q)).
Local Abbreviation app:=(binary TApp).
Local Abbreviation nfact Q op xs:=(ArithmeticNormalizedFacts.fact (normal_table Q)(range Q) op xs).
Local Abbreviation branch:=ArithmeticRelativeHornCases.branch.
Local Abbreviation arg:=ArithmeticRelativeHornArguments.argument.
Local Abbreviation rec:=ArithmeticRelativeHornArguments.recursive_premise.
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Local Abbreviation lam:=(binary TLam).
Definition no_atomic G P n x h A b (M:derives G (conditions P))(R:derives G (nfact P ReadA [n;x;h;lam A b])):derives G Bot.
Proof.
 eapply (ArithmeticNormalizedInversion.selected_view G ReadA 3 TLam [] _ (normal_bound P)(syntax_table P)(dim P)(normal_table P)(range P) [n;x;h;lam A b] _);[reflexivity|exact (normal_model _ _ M)|exact R].
Unshelve. unfold selected;ArithmeticNormalizedInversion.build_plan.
Qed.
Definition events G P n t X:=forall J f (step:bool) w u,move G J f->
 derives J (if step then nfact (rename_parameters f P) WeakTarget [rn f n;rn f t;w;u] else Eq (rn f t)(lam w u))->derives J (rename_formula f X).
Theorem returned G P n t h z A b X (M:derives G (conditions P))(R:derives G (read P n t h z))(E:derives G (Eq z(lam A b)))(use:events G P n t X):derives G X.
Proof.
 assert (src:derives G (read P n t h (lam A b))) by (eapply ArithmeticFactTransport.transport;[|exact R];eqs).
 eapply ArithmeticNormalizedFacts.cases;[|exact (normal_model _ _ M)|exact src];split;[|split;[|split;[|exact tt]]].
 - unfold branch;apply false_elim.
   match goal with |-derives (?I::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 4 G (normal_bound P) I);pose proof (here K I) as data;
   pose (xs:=[n;t;h;lam A b]);pose (args:=fun i=>arg (I::K) read_atomic (syntax_table P)(dim P)(normal_table P)(range P)(slot ReadN)[Var 0;Var 1;unary CVar (Var 2);Var 3] xs i eq_refl data);
   pose proof (args 3) as e;pose proof (ArithmeticReadbackLambdaCases.child (I::K) false (syntax_table P)(dim P)(normal_table P)(range P)(query ReadN xs) data) as r end.
   unfold xs in e;cbn [nth] in e;unfold up in e;rewrite binary_rename in e.
   pose (f:=fun i=>4+i);pose proof (m _ M) as mp;rewrite conditions_rename in mp.
   eapply (no_atomic _ (rename_parameters f P)(Var 0)(Var 1)(Var 2)(rn f A)(rn f b) mp);eapply ArithmeticFactTransport.transport;[|exact r];eqs.
 - unfold branch,raise.
   match goal with |-derives (?I::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 7 G (normal_bound P) I);pose proof (arg (I::K) read_lambda (syntax_table P)(dim P)(normal_table P)(range P)(slot ReadN)(arguments LamNode)[n;t;h;lam A b] 1 eq_refl (here K I)) as e end.
   eapply (use _ _ false (Var 1)(Var 2) m);apply symmetry;exact e.
 - unfold branch,raise.
   match goal with |-derives (?I::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 6 G (normal_bound P) I);pose proof (here K I) as data;pose (xs:=[n;t;h;lam A b]);
   pose (args:=fun i=>arg (I::K) read_expand (syntax_table P)(dim P)(normal_table P)(range P)(slot ReadN)[Var 0;Var 1;binary CConversion (Var 2)(Var 3);Var 4] xs i eq_refl data);
   pose proof (args 0) as en;pose proof (args 1) as et;pose proof (ArithmeticReadbackLambdaCases.child (I::K) true (syntax_table P)(dim P)(normal_table P)(range P)(query ReadN xs) data) as weak end.
   unfold xs in en,et;cbn [nth] in en,et;eapply (use _ _ true (Var 2)(Var 5) m);eapply ArithmeticFactTransport.transport;[|exact weak];eqs.
Qed.
End ArithmeticNeutralSpineTrigger.
Print Assumptions ArithmeticNeutralSpineTrigger.returned.
