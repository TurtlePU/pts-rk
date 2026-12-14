(** The original WeakTarget table has two clauses. Expose the actual
    scope, substitution and shape rows in the first, and the strictly
    smaller original weak certificate in the second. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallBounds ArithmeticAdditionOrder
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticPrefixRules ArithmeticSourceModelWitnesses
 ArithmeticFusedSymbolicHeadStore ArithmeticFusedSymbolicHeadResidual ArithmeticGuardedWeakStripClock ArithmeticFusedSymbolicVectorClock ArithmeticFusedSymbolicVectorEquality ArithmeticParallelPassObservation ArithmeticWeakTargetModelRecovery.
Module ArithmeticGuardedWeakStripBranches.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticGuardedWeakStripClock.ArithmeticGuardedWeakStripClock.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation dev:=ArithmeticFusedSymbolicHeadStore.step. Local Abbreviation res:=ArithmeticFusedSymbolicHeadResidual.result.
Local Abbreviation wk:=ArithmeticWeakTargetModelRecovery.weak. Local Abbreviation app:= (binary TApp). Local Abbreviation lam:=(binary TLam).
Local Abbreviation src p:=(fact(p 10)(Succ(p 9))).
Local Abbreviation sh p d:=(ArithmeticNormalizedFacts.fact(p 8)(Succ(p 7))NShape [d]).
Definition beta_rule:=forall G p n A b a d e u x,derives G (tables p)->
 derives G (sh p d)->derives G (sh p e)->derives G (src p Scope [n;A])->derives G (src p Scope [Succ n;b])->
 derives G (src p Scope [n;a])->derives G (src p Substitute [Zero;a;b;u])->derives G (src p Scope [n;u])->
 derives G (inputs p n (app (lam A b)a)(binary SContract d e)u x)->derives G (res p n (binary SContract d e)u x).
Definition function_rule:=forall G p n f a j g x,derives G (tables p)->derives G (previous p (unary SAppLeft j))->
 derives G (wk(p 7)(p 8)n f j g)->derives G (src p Scope [n;a])->
 derives G (inputs p n (app f a)(unary SAppLeft j)(app g a)x)->derives G (res p n (unary SAppLeft j)(app g a)x).
Definition child G p n f a j g x z (prev:derives G (previous p (unary SAppLeft j)))(w:derives G (wk(p 7)(p 8)n f j g))
 (i:derives G (inputs p n (app f a)(unary SAppLeft j)(app g a)x))(e:derives G (dev p n f z)):derives G (res p n j g z).
Proof.
 pose (bt:=and_left _ _ _ i);pose (bu:=and_left _ _ _ (and_right _ _ _ i));pose (bc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ i))).
 eapply descend;[exact prev|apply ArithmeticPairDeductions.right_bound|];unfold inputs;repeat first [exact w|exact e|apply and_intro].
 - eapply transitive;[apply ArithmeticAdditionOrder.monotone;[apply reflexive|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound]|exact bt].
 - eapply transitive;[apply ArithmeticAdditionOrder.monotone;[apply reflexive|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound]|exact bu].
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact bc].
Qed.
Definition vals c n t u x (i:nat):=nth i [c;n;t;u;x] Zero.
Definition align G p c n t u x C N T U (ec:derives G (Eq c C))(en:derives G (Eq n N))(et:derives G (Eq t T))(eu:derives G (Eq u U))
 (h:derives G (test p (vals c n t u x))):derives G (test p (vals C N T U x)).
Proof. rewrite <-!value;eapply (ArithmeticFusedSymbolicVectorEquality.transport G 5 template p (vals c n t u x) (vals C N T U x));[|rewrite value;exact h].
 intros [|[|[|[|[|i]]]]] l;unfold vals;cbn [nth];first [exact ec|exact en|exact et|exact eu|apply eq_reflexivity|lia].
Qed.
Section Dispatch.
Variables G : list formula. Variables (p:nat->term)(n t c u x:term).
Variables (tab:derives G (tables p))(prev:derives G (previous p c))(inp:derives G (inputs p n t c u x)).
Local Abbreviation args:=[n;t;c;u].
Local Abbreviation q:=(query WeakTarget args).
Definition branch_for cl:=branch cl G (p 7)(p 10)(Succ(p 9))(p 8)(Succ(p 7))q (res p n c u x).
Local Ltac start cl names k :=
 unfold branch_for,branch,raise;rewrite ArithmeticFusedSymbolicHeadResidual.result_ren;
 match goal with |-derives (?A::?K) _=>
 pose (inc:=ArithmeticSourceModelWitnesses.under_block k G (p 7) A);
 pose proof (inc _ tab) as ma;rewrite tables_ren in ma;
 pose proof (inc _ inp) as ip;rewrite inputs_ren in ip;
 pose proof (argument (A::K) cl (p 10)(Succ(p 9))(p 8)(Succ(p 7))(slot WeakTarget) names args 0 eq_refl (here K A)) as en;
 pose proof (argument (A::K) cl (p 10)(Succ(p 9))(p 8)(Succ(p 7))(slot WeakTarget) names args 1 eq_refl (here K A)) as et;
 pose proof (argument (A::K) cl (p 10)(Succ(p 9))(p 8)(Succ(p 7))(slot WeakTarget) names args 2 eq_refl (here K A)) as ec;
 pose proof (argument (A::K) cl (p 10)(Succ(p 9))(p 8)(Succ(p 7))(slot WeakTarget) names args 3 eq_refl (here K A)) as eu;
 cbn [nth] in en,et,ec,eu;
 eapply imp_elim;[|exact ip];eapply (align _ _ _ _ _ _ _ _ _ _ _ ec en et eu)
 end.
Local Ltac ext cl j op vs:=eapply (external_premise _ cl (p 10)(Succ(p 9))(p 8)(Succ(p 7)) q j op vs);[cbn;lia|reflexivity|apply here].
Local Ltac rec cl j op vs:=eapply (recursive_premise _ cl (p 10)(Succ(p 9))(p 8)(Succ(p 7)) q j (slot op) vs);[cbn;lia|reflexivity|apply here].
Definition beta (rule:beta_rule):branch_for target_beta.
Proof.
 start target_beta [Var 0;app (lam (Var 1)(Var 2))(Var 3);binary SContract (Var 4)(Var 5);Var 6] 7.
 apply imp_intro;eapply rule;[apply under;exact ma| | | | | | | |apply here];apply under.
 - rec target_beta 0 NShape [Var 4].
 - rec target_beta 1 NShape [Var 5].
 - ext target_beta 0 Scope [Var 0;Var 1].
 - ext target_beta 1 Scope [Succ(Var 0);Var 2].
 - ext target_beta 2 Scope [Var 0;Var 3].
 - ext target_beta 3 Substitute [Zero;Var 3;Var 2;Var 6].
 - ext target_beta 4 Scope [Var 0;Var 6].
Qed.
Definition function (rule:function_rule):branch_for target_function.
Proof.
 start target_function [Var 0;app(Var 1)(Var 2);unary SAppLeft(Var 3);app(Var 4)(Var 2)] 5.
 apply imp_intro;eapply rule;[apply under;exact ma| | | |apply here];apply under.
 - pose proof (inc _ prev) as pr;rewrite prev_ren in pr;eapply ArithmeticPrefixRules.restrict;[exact pr|eapply right_equality;[exact ec|apply reflexive]].
 - rec target_function 0 WeakTarget [Var 0;Var 1;Var 3;Var 4].
 - ext target_function 0 Scope [Var 0;Var 2].
Qed.
End Dispatch.
Theorem dispatch (b:beta_rule)(f:function_rule):local.
Proof. intros G p n t c u x m prev i;eapply (ArithmeticNormalizedFacts.cases G WeakTarget);[split;[exact (beta _ _ _ _ _ _ _ m i b)|split;[exact (function _ _ _ _ _ _ _ m prev i f)|exact tt]]|
 eapply and_left;eapply and_right;exact m|eapply and_left;do 3 eapply and_right;exact i]. Qed.
End ArithmeticGuardedWeakStripBranches.
Print Assumptions ArithmeticGuardedWeakStripBranches.dispatch.
