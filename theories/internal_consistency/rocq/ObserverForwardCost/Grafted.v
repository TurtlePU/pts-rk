(** Discharge the measured cut at depth zero with the actual argument bank. *)
From Stdlib Require Import List.
From ManuscriptObservationCost Require Import Construct.
From ObserverSubstitution Require Import VariableWitness ShiftResources PullLookup PullResources.
From ObserverForwardCost Require Import CostLinks Bank Induction Selection GraftCosts.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticMultiplicationOrder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation sh:=shift_term.
Local Abbreviation rn:=rename_term.
Local Abbreviation cell:=(binary GExtend).
Definition priced V H c a E y q p limit:=BEx V (And (fact (sh H) (Succ (sh V)) Tree [sh a;sh E;sh y;sh q;Var 0])
 (CostLinks.output (act sh c) true (sh q) (Var 0) (sh p) (sh limit))).
Lemma priced_ren V H c a E y q p limit f:rename_formula f (priced V H c a E y q p limit)=priced (rn f V) (rn f H) (act (rn f) c)
 (rn f a) (rn f E) (rn f y) (rn f q) (rn f p) (rn f limit).
Proof. destruct c;unfold priced,BEx;cbn [rename_formula];rewrite fact_rename,output_ren;unfold CostLinks.act;cbn [CostLinks.carrier CostLinks.table CostLinks.factor map rename_term];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma write G V H c a E y q e p h limit (O:derives G (fact H (Succ V) Tree [a;E;y;q;e]))
 (W:derives G (weight c true q e p h)) (C:derives G (Le h limit)):derives G (priced V H c a E y q p limit).
Proof. destruct c;apply (ex_intro _ _ e);unfold inst;cbn [subst_formula];rewrite fact_subst,output_sub;unfold CostLinks.act;cbn [map CostLinks.carrier CostLinks.table CostLinks.factor subst_term replace_zero];rewrite !instantiate_shift_term;apply and_intro;[exact (Payment.within _ _ _ _ _ 4 O)|apply and_intro;[exact O|eapply CostLinks.offer;eassumption]]. Qed.
Definition result (P:config) a E y q p:=priced (new_bound P) (new_table P) (rates P) a E y q p (Mul (factor (rates P)) (factor (rates P))).
Lemma result_ren P a E y q p f:rename_formula f (result P a E y q p)=result (mapped (rn f) P) (rn f a) (rn f E) (rn f y) (rn f q) (rn f p).
Proof. unfold result;rewrite priced_ren;reflexivity. Qed.
Ltac carry mv h:=let z:=fresh in pose proof (mv _ h) as z;unfold old,new,rawf in z;
 rewrite ?ready_ren,?weight_ren,?mass_ren,?fact_rename in z;cbn [map rename_formula rename_term] in z;
 rewrite ?ArithmeticBinaryConstructors.binary_rename,?ArithmeticCallSyntax.pair_rename,?ArithmeticArgumentPruning.unary_rename in z;clear h;rename z into h.
Lemma body G P a E xs u b y q d ds p h x j (M:derives G (ready P)) (C:derives G (rawf P Substitute [Zero;u;b;y]))
 (B:derives G (old P Tree [a;cell E xs;b;q;d])) (D:derives G (old P Children [a;E;u;xs;ds]))
 (wb:derives G (weight (rates P) true q d p h)) (wa:derives G (weight (rates P) false xs ds x j))
 (bh:derives G (Le h (factor (rates P)))) (bj:derives G (Le j (factor (rates P)))):derives G (result P a E y q p).
Proof.
 pose (md:=and_left _ _ _ M).
 assert (A:derives G (aligned P Zero a (cell E xs) E u)).
 { apply and_intro;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|apply and_intro].
   - apply PullLookup.base,PullResources.from_models,md.
   - eapply Selection.initial;[apply and_intro;[exact md|exact (and_left _ _ _ (financing _ _ M))]|exact D|exact wa|exact bj]. }
 pose (reb:=GraftCosts.substitute _ _ true _ _ _ _ _ _ _ _ _ M B C A).
 eapply use_rebuilt;[exact reb|];intros J f e mv _ link obs;rewrite result_ren.
 carry mv wb;carry mv bh. pose (out:=CostLinks.get _ _ _ _ _ _ _ _ link wb).
 eapply open_output;[exact out|];intros K g z move price row;rewrite result_ren;carry move obs;carry move bh.
 eapply write;[exact obs|exact row|eapply transitive;[exact price|apply ArithmeticMultiplicationOrder.right_monotone;exact bh]].
Qed.
Print Assumptions body.
