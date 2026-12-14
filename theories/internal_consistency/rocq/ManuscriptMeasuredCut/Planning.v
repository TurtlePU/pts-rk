(** Primitive clauses see their canonical operand height.  The recursive
    execution keeps the measured height and the original height allowance. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require CutCodomain CutRequests CutBranches CutState CutAppPorts.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedApplication Require Payment.
From ManuscriptFundedReplay Require Inputs.
From ManuscriptFundedStructural Require Moves.
From ManuscriptPassRounds Require Import RoundPath.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticMultiplicationOrder ArithmeticProductComparison ArithmeticDiscreteOrder ArithmeticInductionSyntax
 ArithmeticClauseRenaming ArithmeticFormulaSubstitution ArithmeticTermTowerBounds ArithmeticScopeCarrier.
From ManuscriptFormationStages Require StagePrice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation st := subst_term.
Local Abbreviation le G n m := (derives G(Le n m)).
Definition inflate W s:=Add s(Mul(Add(Succ(Succ Zero))W)s).
Definition board(e:env)i:=match i with 8=>inflate(e 1)(e 8)|11=>e 9|_=>e i end.
Definition request mode:=call(Frame.rel mode)[Var 0;Var 1;Var 2;Var 3](board(tailvars 4)).
Lemma moved e f i:act f(board e)i=board(act f e)i.
Proof. do 12 (destruct i as [|i];[reflexivity|]);reflexivity. Qed.
Lemma applied e f i:st f(board e i)=board(mapped(st f)e)i.
Proof. do 12 (destruct i as [|i];[reflexivity|]);reflexivity. Qed.
Lemma frame mode e tape j y seed:
 CutRequests.match_frame request mode e tape j y seed=
 CutRequests.match_frame Frame.rel mode(board e)tape j y seed.
Proof. unfold CutRequests.match_frame,call at 1;unfold request;rewrite call_sub.
 cbn [map subst_term fields]. apply call_ext;intro i;apply applied. Qed.
Lemma bounded_request mode:bounded(request mode).
Proof. apply call_bounded,CutCodomain.bounded_relation,Frame.bounded_opened. Qed.

Definition allowance W c:=ArithmeticScopeCarrier.scope_limit(StagePrice.cost W(inflate W c)).
Lemma fee G W c lo (w:le G W lo)(key:le G c lo):
 le G(allowance W c)(ArithmeticTermTowerBounds.iterate 2442 lo).
Proof.
 pose(a:=StagePrice.inputs W c).
 assert(fit:forall i,le G(a i)lo)by(intros [|i];[exact w|exact key]).
 eapply transitive;[exact(ArithmeticTermTowerBounds.expression_bound (allowance(Var 0)(Var 1))G a lo fit)|].
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Lemma compose X e:subst_formula e(subst_formula(board Var)X)=subst_formula(board e)X.
Proof. rewrite ArithmeticSubstitutionComposition.formula_comp;apply ArithmeticFormulaSubstitution.subst_formula_ext.
 intro i;apply applied. Qed.
Definition ambient(e:env):=And(subst_formula(board e)(And(Inputs.ambient Var)(CutBranches.setup Var)))
 (Le(e 11)(e 0)).
Lemma ambient_at e:subst_formula e(ambient Var)=ambient e.
Proof. unfold ambient;change (And(subst_formula e(subst_formula(board Var)(And(Inputs.ambient Var)(CutBranches.setup Var))))(Le(e 11)(e 0))=And(subst_formula(board e)(And(Inputs.ambient Var)(CutBranches.setup Var)))(Le(e 11)(e 0))).
 exact(f_equal (fun X=>And X(Le(e 11)(e 0))) (compose _ e)). Qed.
Theorem ready G mode e v s
 (source:le G(e 9)(e 1))
 (state:derives G(CutState.ready request mode e v s)):
 derives G(CutState.ready Frame.rel mode(board e)v(inflate(e 1)s)).
Proof.
 pose(bounds:=CutBranches.bounds _ _ _ _ _ _ state).
 pose(paid:=and_left _ _ _ bounds). pose(limit:=and_right _ _ _ bounds).
 pose(h:=transitive _ _ _ _ (CutAppPorts.height G mode e v)paid).
 pose(k:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G(v 7)
    (if mode then Mul(CutState.rate e)(v 2) else v 2))paid).
 apply and_intro;[pose proof(and_left _ _ _ state)as link;exact(eq_rect _ (derives G) link _ (frame mode e(v 4)(v 1)(v 3)(v 6)))|].
 pose(rest:=and_right _ _ _ state).
 apply and_intro;[exact(and_left _ _ _ rest)|]. pose(tail:=and_right _ _ _ rest).
 apply and_intro;[exact(and_left _ _ _ tail)|].
 apply and_intro;[exact(and_left _ _ _(and_right _ _ _ tail))|]. apply and_intro.
 - destruct mode.
   + apply ArithmeticAdditionOrder.monotone;[exact k|].
     apply ArithmeticProductComparison.monotone;[apply ArithmeticAdditionOrder.right_monotone;exact source|exact h].
   + eapply transitive;[exact paid|apply ArithmeticAdditionCancellation.extend_right].
 - apply ArithmeticAdditionOrder.monotone;[exact limit|apply ArithmeticMultiplicationOrder.right_monotone;exact limit].
Qed.
Definition choice s t:=Or(Eq Zero s)(Eq(Succ t)s).
Lemma choose G s Z (use:forall J f,mv G J f->forall t,derives J(choice(rn f s)t)->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply or_elim;[exact(ArithmeticDiscreteOrder.discrete G Zero s(zero _ _))| |].
 - rewrite <-(ArithmeticInductionSyntax.rename_identity Z);refine(use _ id _ Zero _);[intros F H;rewrite ArithmeticInductionSyntax.rename_identity;apply under,H|].
   rewrite ArithmeticClauseRenaming.term_identity;apply or_left,here.
 - eapply(Payment.open_clock _ s _ (Payment.positive _ _ (here _ _))).
   intros J f t m pred;refine(use J f _ t _);[intros F H;apply m,under,H|apply or_right;exact pred].
Qed.
Lemma predecessor G W s t z (chosen:derives G(choice s t))(before:derives G(Eq(Succ z)(inflate W s))):
 derives G(Eq(Succ t)s).
Proof.
 eapply or_elim;[exact chosen| |apply here]. apply false_elim.
 eapply imp_elim;[apply arithmetic,successor_nonzero|].
 eapply ArithmeticEquality.transitivity;[apply under,before|].
 unfold inflate;eapply ArithmeticEquality.transitivity.
 - apply ArithmeticEquality.addition;[apply ArithmeticEquality.symmetry,here|].
   eapply ArithmeticEquality.transitivity;[apply ArithmeticEquality.multiplication_right,ArithmeticEquality.symmetry,here|apply arithmetic,multiplication_zero].
 - apply arithmetic,addition_zero.
Qed.
Print Assumptions ready.
Print Assumptions fee.
