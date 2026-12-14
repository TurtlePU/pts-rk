(** A weak step of an application exposes either the actual raw beta contraction or a single step of its function. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeDeductions ArithmeticReadbackConstructors ArithmeticDiscreteOrder ArithmeticStructuralCallBounds ArithmeticCallBounds ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedInversion ArithmeticHereditaryNormalSetup
 ArithmeticRelativeHornCases ArithmeticRelativeHornActions ArithmeticRelativeHornArguments ArithmeticReadbackNodeCases ArithmeticReadbackLambdaCases ArithmeticReadbackFunctionSyntax ArithmeticRigidReadback
 ArithmeticCapturedBetaEndpoint ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallCongruence ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticDomainSyntax ArithmeticTypedSourcePackets.
Module ArithmeticCapturedWeakApplication.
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
Local Abbreviation weak Q n t h v:=(nfact Q WeakTarget [n;t;h;v]).
Local Abbreviation sub Q a b t:=(ArithmeticCheckerFacts.fact (syntax_table Q)(dim Q) Substitute [Zero;a;b;t]).
Definition beta G Q (n:term) F a w t X:=forall J f A b d e,move G J f->derives J (Eq (rn f F)(lam A b))->
 derives J (Eq (rn f w)(binary SContract d e))->derives J (sub (rename_parameters f Q)(rn f a) b (rn f t))->derives J (rename_formula f X).
Definition function G Q n F a w t X:=forall J f h Y,move G J f->
 derives J (Eq (rn f w)(unary SAppLeft h))->derives J (Eq (rn f t)(app Y (rn f a)))->
 derives J (weak (rename_parameters f Q)(rn f n)(rn f F) h Y)->derives J (rename_formula f X).
Theorem project G Q n F a w t X (M:derives G (conditions Q))(S:derives G (weak Q n (app F a) w t))
 (contract:beta G Q n F a w t X)(left:function G Q n F a w t X):derives G X.
Proof.
 eapply ArithmeticNormalizedFacts.cases;[|exact (normal_model _ _ M)|exact S];split;[|split;[|exact tt]].
 - unfold branch,raise.
   match goal with |-derives (?Ctx::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 7 G (normal_bound Q) Ctx);pose proof (here K Ctx) as inst;
   pose (xs:=[n;app F a;w;t]);pose (args:=fun i=>arg (Ctx::K) target_beta (syntax_table Q)(dim Q)(normal_table Q)(range Q)(slot WeakTarget)[Var 0;app (lam (Var 1)(Var 2))(Var 3);binary SContract (Var 4)(Var 5);Var 6] xs i eq_refl inst);
   pose proof (args 1) as ei;pose proof (args 2) as ec;pose proof (args 3) as eo;
   pose proof (ArithmeticRelativeHornArguments.external_premise (Ctx::K) target_beta (syntax_table Q)(dim Q)(normal_table Q)(range Q)(query WeakTarget xs) 3 Substitute [Zero;Var 3;Var 2;Var 6] ltac:(cbn;lia) eq_refl inst) as raw end.
   unfold xs in ei,ec,eo;cbn [nth] in ei,ec,eo;unfold up in ei;rewrite binary_rename in ei;pose proof (binary_second _ _ _ _ _ _ ei) as ea.
   eapply (contract _ _ (Var 1)(Var 2)(Var 4)(Var 5) m);[apply symmetry;eapply binary_first;exact ei|apply symmetry;exact ec|eapply ArithmeticFactTransport.transport;[|exact raw];eqs].
 - unfold branch,raise.
   match goal with |-derives (?Ctx::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 5 G (normal_bound Q) Ctx);pose proof (here K Ctx) as inst;
   pose (xs:=[n;app F a;w;t]);pose (args:=fun i=>arg (Ctx::K) target_function (syntax_table Q)(dim Q)(normal_table Q)(range Q)(slot WeakTarget)[Var 0;app (Var 1)(Var 2);unary SAppLeft (Var 3);app (Var 4)(Var 2)] xs i eq_refl inst);
   pose proof (args 0) as en;pose proof (args 1) as ei;pose proof (args 2) as ec;pose proof (args 3) as eo;
   pose proof (rec (Ctx::K) target_function (syntax_table Q)(dim Q)(normal_table Q)(range Q)(query WeakTarget xs) 0 (slot WeakTarget)[Var 0;Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl inst) as rw end.
   unfold xs in en,ei,ec,eo;cbn [nth] in en,ei,ec,eo;unfold up in ei;rewrite binary_rename in ei;pose proof (binary_first _ _ _ _ _ _ ei) as ef;pose proof (binary_second _ _ _ _ _ _ ei) as ea.
   eapply (left _ _ (Var 3)(Var 4) m);[apply symmetry;exact ec|eapply transitivity;[apply symmetry;exact eo|apply binary_equal;[apply eq_reflexivity|exact ea]]|eapply ArithmeticFactTransport.transport;[|exact rw];eqs].
Qed.
End ArithmeticCapturedWeakApplication.
Print Assumptions ArithmeticCapturedWeakApplication.project.
