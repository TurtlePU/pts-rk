(** Open both true child packets at the previous digit and recover the cheap
    context certificate from the literal equality in the second slot. *)
From Stdlib Require Import List Lia.
From ManuscriptNestedFamily Require Pick Source.
From ManuscriptMeasuredRules Require Stronger Ports.
From ManuscriptMeasuredCongruence Require Input Rows.
From ManuscriptMeasuredBinder Require Bank.
From ManuscriptMeasuredEqualityCaller Require Assembly.
From ManuscriptFullCutFunding Require Prior.
From ManuscriptFormationGraph Require ProductRows Application MeasuredRow RuleGraph.
From ManuscriptFormationOperator Require Tiles Side Carriers.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceContextOrigin ArithmeticTypedSourceTreeViews
 ArithmeticModelCarrier ArithmeticBinaryConstructors ArithmeticArgumentPruning.
Import ListNotations ArithmeticTreeCodes.ArithmeticTreeCodes StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation node:=RuleGraph.application_eq.
Local Abbreviation rn:=rename_term.
Local Abbreviation U:=(unary TSort).
Section Consumer.
Variable consume:Pick.use.
Lemma from_parts G W R lo out a w p q P H (D:Input.data G W R lo out a p q)
 (raw:derives G(model lo P(Succ lo)))(dim:derives G(Depth.model lo H))
 (parts:derives G(ProductRows.data(Pick.params lo P H a p)w)):
 derives G(Pick.output out a p q).
Proof.
 pose(fund:=Input.ticket D).
 pose(eqarg:=and_left _ _ _(Ports.child G W R lo out node a[p;q]1 eq_refl ltac:(cbn;lia)fund)).
 pose(ctx:=ArithmeticTypedSourceContextOrigin.present G W R q ArithmeticTypedSourceContextOrigin.equal_case
    (a 0)(a 1)(pair_term(a 8)(pair_term(a 9)(a 4)))(Input.raw D)eqarg).
 pose(both:=Ports.sides G W R lo out node a[p;q]1(a 0)(a 1)(a 8)(a 9)(a 4)eq_refl ltac:(cbn;lia)eq_refl fund).
 pose(op:=Bank.common _ _ _ _ _ _ raw dim(and_left _ _ _ both)).
 eapply(ArithmeticTypedSourceContextOrigin.with_found _ _ _ _ _ _ _ ctx).
 intros J f s m fit seed;rewrite Pick.output_ren.
 pose(site:=Input.move _ _ _ _ _ _ _ _ _ _ m D).
 pose proof(m _ raw)as M;rewrite model_rename in M.
 pose proof(m _ dim)as N;rewrite Depth.model_ren in N.
 pose proof(m _ parts)as F;rewrite Application.data_ren in F.
 pose proof(m _ op)as arg;rewrite MeasuredRow.ren,ArithmeticTypedSourceTreeViews.tj_rename in arg.
 pose(copy:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (and_left _ _ _(Input.ticket site))(Input.raw site)M seed).
 exact(Pick.with_seed site M N F consume s copy fit arg).
Qed.
Theorem classifier:Assembly.application_classifier.
Proof.
 intros G W R lo out a p q raw tree guard credit.
 pose(fund:=Stronger.forget G W R lo out node a[p;q]eq_refl tree credit).
 pose(D:=Input.Data _ _ _ _ _ _ _ _ raw tree guard fund).
 pose(formed:=Stronger.classifier G W R lo out node a[p;q]0(a 0)(a 1)(a 6)(a 7)(binary TPi(a 4)(a 5))
  eq_refl ltac:(cbn;lia)eq_refl credit).
 change(derives G(Pick.output out a p q)).
 eapply(Prior.from_operator _ _ _ _ _ _ _ _ formed);intros J f m P V T g M N width prod;rewrite Pick.output_ren.
 pose(I:=Input.move _ _ _ _ _ _ _ _ _ _ m D).
 eapply(Tiles.open_tables J(rn f lo)(rn f lo)Zero);intros K k move Q H off _ _ bank;rewrite Pick.output_ren.
 pose(M0:=and_left _ _ _ bank);pose(N0:=and_left _ _ _(and_right _ _ _ bank)).
 pose(site:=Input.move _ _ _ _ _ _ _ _ _ _ move I).
 pose proof(move _ M)as m1;rewrite model_rename in m1.
 pose proof(move _ N)as n1;rewrite Depth.model_ren in n1.
 pose proof(move _ prod)as op;rewrite MeasuredRow.ren,ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename,
  ArithmeticArgumentPruning.unary_rename in op.
 pose(common:=Carriers.pack _ _ _ _ _ _ _ _ _ _ _ m1 M0 n1 N0(reflexive _ _)(move _ width)op).
 pose(halves:=Application.family _ _ _ _ _ _ _ _ _ _ _ M0 N0 common).
 eapply(ProductRows.take _ _ _ halves);intros L l w next F;rewrite Pick.output_ren.
 pose proof(next _ M0)as M';rewrite model_rename in M'.
 pose proof(next _ N0)as N';rewrite Depth.model_ren in N'.
 exact(from_parts _ _ _ _ _ _ w _ _ _ _ (Input.move _ _ _ _ _ _ _ _ _ _ next site)M' N' F).
Qed.
End Consumer.
Print Assumptions classifier.
