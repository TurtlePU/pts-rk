(** Instantiate the literal seven readback clauses in the script induction.
    At a weak expansion the same observer serves the weak step and the IH. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticBinaryConstructors
 ArithmeticReadbackNodeCases ArithmeticReadbackFunctionSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions ArithmeticRelativeHornArguments ArithmeticPairDeductions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticFusedZeroFrameWitnesses ArithmeticFusedSymbolicHeadOperations ArithmeticFusedSymbolicHeadStore
 ArithmeticDevelopedReadback ArithmeticDevelopedReadbackRows ArithmeticDevelopedReadbackStructure ArithmeticDevelopedReadbackWeak
 ArithmeticDevelopedReadbackInduction ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation.
Module ArithmeticDevelopedReadbackCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
 ArithmeticDevelopedReadback.ArithmeticDevelopedReadback ArithmeticDevelopedReadbackRows.ArithmeticDevelopedReadbackRows.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation op:=ArithmeticReadbackFunctionSyntax.op. Local Abbreviation step:=ArithmeticFusedSymbolicHeadStore.step.
Local Abbreviation kind:=ArithmeticReadbackNodeCases.normal. Local Abbreviation cls:=ArithmeticReadbackNodeCases.clause.
Section Clauses.
Variables (G:list formula)(p:nat->term)(n t d u y:term).
Hypotheses (M:models G p)(ih:derives G(ArithmeticDevelopedReadbackInduction.previous p d))(dev:derives G(step p n t y)).
Definition branch_of b cl:=branch cl G (p 8)(p 7)(Succ(p 6))(p 9)(Succ(p 8))(query (op b)[n;t;d;u])
 (result p b n y d u).
Local Ltac setup b cl args k source :=
 unfold branch_of,branch,raise;rewrite result_ren;
 match goal with |-derives (?A::?C) _=>
 let m:=fresh "rel" in pose proof (ArithmeticFusedZeroFrameWitnesses.raised k (p 8) G A) as m;
 pose proof (move_models _ _ _ _ m M) as world;
 pose proof (m _ dev) as developed;rewrite ArithmeticFusedSymbolicHeadOperations.step_ren in developed;
 pose proof (m _ ih) as prior;rewrite ArithmeticDevelopedReadbackInduction.prev_ren in prior;
 pose proof (m _ source) as read0;rewrite input_ren in read0;
 let arg:=constr:(argument (A::C) cl (p 7)(Succ(p 6))(p 9)(Succ(p 8))(slot(op b)) args [n;t;d;u]) in
 pose proof (arg 0 eq_refl (here _ _)) as E0;pose proof (arg 1 eq_refl(here _ _)) as E1;
 pose proof (arg 2 eq_refl (here _ _)) as E2;pose proof(arg 3 eq_refl(here _ _)) as E3;
 cbn [nth] in E0,E1,E2,E3;
 pose proof (input_fields _ _ b _ _ _ _ _ _ _ _ E0 E1 E2 E3 read0) as source_read;
 eapply (start _ _ b _ _ _ _ _ _ _ _ _ E0 E1 E2 E3);[|exact developed] end.
Local Ltac premise cl b i o args :=match goal with |-derives ?K _=>
 exact (recursive_premise K cl (p 7)(Succ(p 6))(p 9)(Succ(p 8))(query (op b)[n;t;d;u]) i (slot o)args ltac:(cbn;lia) eq_refl (here _ _)) end.
Definition sort (r:derives G(input p false n t d u)):branch_of false read_sort.
Proof. setup false read_sort [Var 0;unary TSort (Var 1);atom TSort;unary TSort(Var 1)] 2 r;
 exact (ArithmeticDevelopedReadbackStructure.leaf _ _ false _ _ _ _ world source_read). Defined.
Definition variable (r:derives G(input p false n t d u)):branch_of false read_variable.
Proof. setup false read_variable [Var 0;unary TVar (Var 1);atom TVar;unary TVar(Var 1)] 2 r;
 exact (ArithmeticDevelopedReadbackStructure.leaf _ _ true _ _ _ _ world source_read). Defined.
Definition atomic (r:derives G(input p true n t d u)):branch_of true read_atomic.
Proof.
 setup true read_atomic [Var 0;Var 1;unary CVar(Var 2);Var 3] 4 r.
 eapply ArithmeticDevelopedReadbackWeak.promote;[exact world|exact source_read|].
 eapply smaller;[exact prior|eapply right_equality;[exact E2|apply ArithmeticPairDeductions.right_bound]|
   premise read_atomic true 0 ReadA [Var 0;Var 1;Var 2;Var 3]].
Defined.
Definition expand (r:derives G(input p true n t d u)):branch_of true read_expand.
Proof.
 setup true read_expand [Var 0;Var 1;binary CConversion (Var 2)(Var 3);Var 4] 6 r.
 eapply (ArithmeticDevelopedReadbackWeak.expand _ _ (Var 0)(Var 1)(Var 2)(Var 5)(Var 3)(Var 4)world source_read).
 - premise read_expand true 0 WeakTarget [Var 0;Var 1;Var 2;Var 5].
 - eapply smaller;[exact prior|eapply right_equality;[exact E2|apply second_bound]|
     premise read_expand true 1 ReadN [Var 0;Var 5;Var 3;Var 4]].
Defined.
Definition node q (r:derives G(input p (kind q)n t d u)):branch_of (kind q)(cls q).
Proof.
 destruct q;
 first [setup false read_product (ArithmeticReadbackNodeCases.arguments PiNode) 7 r|
        setup true read_lambda (ArithmeticReadbackNodeCases.arguments LamNode) 7 r|
        setup false read_application (ArithmeticReadbackNodeCases.arguments AppNode) 7 r].
 all: let make q0 b0:=
   match goal with |-row ?K _ _ _ _ _ _ =>
   pose proof (ArithmeticReadbackNodeCases.first_premise K q0 (p 7)(Succ(p 6))(p 9)(Succ(p 8))(query(op b0)[n;t;d;u])(here _ _)) as ca;
   pose proof (ArithmeticReadbackNodeCases.second_premise K q0 (p 7)(Succ(p 6))(p 9)(Succ(p 8))(query(op b0)[n;t;d;u])(here _ _)) as cb;
   eapply (ArithmeticDevelopedReadbackStructure.node K _ q0 _ _ _ _ _ _ _ world source_read);
   [eapply smaller;[exact prior|eapply right_equality;[exact E2|apply first_bound]|exact ca]|
    eapply smaller;[exact prior|eapply right_equality;[exact E2|apply second_bound]|exact cb]] end
 in first [make PiNode false|make LamNode true|make AppNode false].
Defined.
End Clauses.
Definition actual G p b n t d u y (M:models G p)(ih:derives G(ArithmeticDevelopedReadbackInduction.previous p d))
 (r:derives G(input p b n t d u))(e:derives G(step p n t y)):derives G(result p b n y d u).
Proof.
 destruct b;eapply ArithmeticNormalizedFacts.cases;[|exact (source_normal M)|exact r| |exact (source_normal M)|exact r].
 - split;[exact (atomic _ _ _ _ _ _ _ M ih e r)|split;[exact (node _ _ _ _ _ _ _ M ih e LamNode r)|split;[exact (expand _ _ _ _ _ _ _ M ih e r)|exact tt]]].
 - split;[exact (sort _ _ _ _ _ _ _ M ih e r)|split;[exact (variable _ _ _ _ _ _ _ M ih e r)|split;[exact (node _ _ _ _ _ _ _ M ih e PiNode r)|split;[exact (node _ _ _ _ _ _ _ M ih e AppNode r)|exact tt]]]].
Defined.
Definition handlers:ArithmeticDevelopedReadbackInduction.handlers.
Proof.
 intros G p b n t d u y m ih r e.
 eapply observed;[|exact e].
 eapply ArithmeticDevelopedReadbackStructure.any;[exact m|exact r|];intros J f z move dev.
 eapply actual;[exact(move_models _ _ _ _ move m)|pose proof(move _ ih) as i;rewrite ArithmeticDevelopedReadbackInduction.prev_ren in i;exact i|
 pose proof(move _ r) as a;rewrite input_ren in a;exact a|exact dev].
Defined.
Theorem forward G p b n t d u y (M:models G p)(r:derives G(input p b n t d u))(e:derives G(edge p n t y)):
 derives G(result p b n y d u).
Proof. exact (ArithmeticDevelopedReadbackInduction.derive handlers _ _ _ _ _ _ _ _ M r e). Qed.
End ArithmeticDevelopedReadbackCases.
Print Assumptions ArithmeticDevelopedReadbackCases.forward.
