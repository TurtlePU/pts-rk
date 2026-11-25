(** Invert the actual read of a substituted application, retaining the two child reads or the smaller conversion continuation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeDeductions ArithmeticReadbackConstructors ArithmeticDiscreteOrder ArithmeticStructuralCallBounds ArithmeticCallBounds ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedInversion ArithmeticHereditaryNormalSetup
 ArithmeticRelativeHornCases ArithmeticRelativeHornActions ArithmeticRelativeHornArguments ArithmeticReadbackNodeCases ArithmeticReadbackLambdaCases ArithmeticReadbackFunctionSyntax ArithmeticRigidReadback
 ArithmeticCapturedBetaEndpoint ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallCongruence ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticDomainSyntax ArithmeticTypedSourcePackets.
Module ArithmeticCapturedApplicationRead.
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
Definition neutral G Q n F A d z X (certificate:term->term->term):=forall J f dh dk U V,move G J f->
 derives J (Eq (rn f z)(app U V))->derives J (Eq (rn f d)(certificate dh dk))->
 derives J (nfact (rename_parameters f Q) ReadA [rn f n;rn f F;dh;U])->
 derives J (read (rename_parameters f Q)(rn f n)(rn f A) dk V)->derives J (rename_formula f X).
Definition conversion G Q n F A d z X:=forall J f w h t,move G J f->
 derives J (Eq (rn f d)(binary CConversion w h))->
 derives J (nfact (rename_parameters f Q) WeakTarget [rn f n;app (rn f F)(rn f A);w;t])->
 derives J (read (rename_parameters f Q)(rn f n) t h (rn f z))->derives J (rename_formula f X).
Definition atomic G Q n F A d z X (M:derives G (conditions Q))(R:derives G (nfact Q ReadA [n;app F A;d;z]))(use:neutral G Q n F A d z X app):derives G X.
Proof.
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticNormalizedInversion.atomic_invert G TApp _ _ _ _ _ n _ d z (normal_model _ _ M) R)];split;[|exact tt].
 unfold branch,raise.
 match goal with |-derives (?Ctx::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 7 G (normal_bound Q) Ctx);pose proof (here K Ctx) as inst;
 pose (xs:=[n;app F A;d;z]);pose (args:=fun i=>arg (Ctx::K) read_application (syntax_table Q)(dim Q)(normal_table Q)(range Q)(slot ReadA)(arguments AppNode) xs i eq_refl inst);
 pose proof (args 0) as en;pose proof (args 1) as ei;pose proof (args 2) as ec;pose proof (args 3) as eo;
 pose proof (first_premise _ AppNode _ _ _ _ (query ReadA xs) inst) as rf;pose proof (second_premise _ AppNode _ _ _ _ (query ReadA xs) inst) as ra end.
 unfold xs in en,ei,ec,eo;cbn [arguments nth] in en,ei,ec,eo;unfold up in ei;rewrite binary_rename in ei.
 pose proof (binary_first _ _ _ _ _ _ ei) as ef;pose proof (binary_second _ _ _ _ _ _ ei) as ea.
 eapply (use _ _ (Var 3)(Var 4)(Var 5)(Var 6) m);[apply symmetry;exact eo|apply symmetry;exact ec| |].
 - eapply ArithmeticFactTransport.transport;[|exact rf];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact ra];eqs.
Qed.
Definition wrap d e:=unary CVar (app d e).
Theorem observe G Q n F A d z X (M:derives G (conditions Q))(R:derives G (read Q n (app F A) d z))
 (keep:neutral G Q n F A d z X wrap)(step:conversion G Q n F A d z X):derives G X.
Proof.
 eapply ArithmeticNormalizedFacts.cases;[|exact (normal_model _ _ M)|exact R];split;[|split;[|split;[|exact tt]]].
 - unfold branch,raise.
   match goal with |-derives (?Ctx::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 4 G (normal_bound Q) Ctx);pose proof (here K Ctx) as inst;
   pose (xs:=[n;app F A;d;z]);pose (args:=fun i=>arg (Ctx::K) read_atomic (syntax_table Q)(dim Q)(normal_table Q)(range Q)(slot ReadN)[Var 0;Var 1;unary CVar(Var 2);Var 3] xs i eq_refl inst);
   pose proof (args 0) as en;pose proof (args 1) as ei;pose proof (args 2) as ec;pose proof (args 3) as eo;
   pose proof (ArithmeticReadbackLambdaCases.child (Ctx::K) false (syntax_table Q)(dim Q)(normal_table Q)(range Q)(query ReadN xs) inst) as read0 end.
   unfold xs in en,ei,ec,eo;cbn [nth] in en,ei,ec,eo;unfold up in ei;rewrite binary_rename in ei.
   pose (f:=fun ii=>4+ii);pose (q:=rename_parameters f Q).
   assert (ra:derives _ (nfact q ReadA [rn f n;app (rn f F)(rn f A);Var 2;rn f z])) by (eapply ArithmeticFactTransport.transport;[|exact read0];eqs).
   eapply (atomic _ q (rn f n)(rn f F)(rn f A)(Var 2)(rn f z));[pose proof (m _ M) as mq;rewrite conditions_rename in mq;exact mq|exact ra|].
   intros J g dh dk U V mg et ed rf rb;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   pose (fg:=fun i=>g(f i));pose proof (mg _ ec) as eq;cbn [rename_formula] in eq;rewrite ArithmeticArgumentPruning.unary_rename in eq.
   change (derives J (Eq (unary CVar (rn g(Var 2)))(rn g(rn f d)))) in eq;rewrite ArithmeticEquality.rename_term_comp in et,eq.
   eapply (keep J fg dh dk U V (join _ _ _ _ _ m mg));[exact et| | |].
   + eapply transitivity;[apply symmetry;exact eq|unfold wrap,unary;apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact ed]].
   + change (derives J (nfact (rename_parameters g q) ReadA [rn g(rn f n);rn g(rn f F);dh;U])) in rf;unfold q in rf;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in rf;exact rf.
   + unfold q in rb;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in rb;exact rb.
 - unfold branch;apply false_elim.
   match goal with |-derives (?Ctx::?K) _=>pose proof (arg (Ctx::K) read_lambda (syntax_table Q)(dim Q)(normal_table Q)(range Q)(slot ReadN)(arguments LamNode) [n;app F A;d;z] 1 eq_refl (here K Ctx)) as e end.
   cbn [arguments nth] in e;unfold up in e;rewrite binary_rename in e;eapply (ArithmeticTreeDeductions.unary_distinct _ TLam TApp);[discriminate|exact e].
 - unfold branch,raise.
   match goal with |-derives (?Ctx::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 6 G (normal_bound Q) Ctx);pose proof (here K Ctx) as inst;
   pose (xs:=[n;app F A;d;z]);pose (args:=fun i=>arg (Ctx::K) read_expand (syntax_table Q)(dim Q)(normal_table Q)(range Q)(slot ReadN)[Var 0;Var 1;binary CConversion (Var 2)(Var 3);Var 4] xs i eq_refl inst);
   pose proof (args 0) as en;pose proof (args 1) as ei;pose proof (args 2) as ec;pose proof (args 3) as eo;
   pose proof (ArithmeticReadbackLambdaCases.child (Ctx::K) true (syntax_table Q)(dim Q)(normal_table Q)(range Q)(query ReadN xs) inst) as rw;
   pose proof (rec (Ctx::K) read_expand (syntax_table Q)(dim Q)(normal_table Q)(range Q)(query ReadN xs) 1 (slot ReadN) [Var 0;Var 5;Var 3;Var 4] ltac:(cbn;lia) eq_refl inst) as rc end.
   unfold xs in en,ei,ec,eo;cbn [nth] in en,ei,ec,eo;unfold up in ei;rewrite binary_rename in ei.
   eapply (step _ _ (Var 2)(Var 3)(Var 5) m);[apply symmetry;exact ec|eapply ArithmeticFactTransport.transport;[|exact rw];eqs|eapply ArithmeticFactTransport.transport;[|exact rc];eqs].
Qed.
Theorem normal_head G Q n F A h j U V (M:derives G (conditions Q))
 (R:derives G (read Q n (app F A)(wrap h j)(app U V)))(H:derives G (nfact Q ReadA [n;F;h;U])):
 derives G (read Q n F (unary CVar h) U).
Proof.
 eapply (ArithmeticReadbackConstructors.atomic G (normal_bound Q)(syntax_table Q)(dim Q)(normal_table Q) n F h U (normal_model _ _ M) H).
 eapply transitive with (t:=query ReadN [n;app F A;wrap h j;app U V]);[|apply ArithmeticDiscreteOrder.reflects;eapply and_left;exact R].
 unfold query,invoke;cbn [tuple_term];apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply ArithmeticCallBounds.forget_successor,first_bound|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticCallBounds.forget_successor,first_bound]|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply ArithmeticCallBounds.forget_successor,first_bound|apply reflexive].
Qed.
Theorem smaller G d w h (E:derives G (Eq d(binary CConversion w h))):derives G (And (Le (Succ w) d)(Le (Succ h) d)).
Proof. apply and_intro;eapply right_equality;[apply symmetry;exact E|apply first_bound|apply symmetry;exact E|apply second_bound]. Qed.
End ArithmeticCapturedApplicationRead.
Print Assumptions ArithmeticCapturedApplicationRead.observe.
Print Assumptions ArithmeticCapturedApplicationRead.normal_head.
