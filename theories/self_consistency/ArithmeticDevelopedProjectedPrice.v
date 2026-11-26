(** The end digit bounds both fields of a projected result. This sharper
    price fits an entire readback observer inside the compact classifier
    allowance, even after paying for its original and auxiliary tables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTermTowerBounds ArithmeticTypedSourceParallelContractum ArithmeticProjectedSweepTerms
 ArithmeticProjectedSweepWindow ArithmeticNormalHistorySyntax ArithmeticTypedSourceSuperReplayHeight ArithmeticTypedSourceGreedyReplay ArithmeticParallelPassBounds
 ArithmeticNeutralTraceReadback ArithmeticNeutralSquarePrice ArithmeticGreedyBoundedEndpoint ArithmeticGreedyLocalPrice ArithmeticFusedZeroBinderPrice
 ArithmeticSourceModelWitnesses ArithmeticConstructedStandardReadbackSyntax.
Module ArithmeticDevelopedProjectedPrice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value. Local Abbreviation tr:=ArithmeticProjectedSweepTerms.result.
Local Abbreviation it:=iterate. Local Abbreviation sh:=ArithmeticTypedSourceParallelContractum.shared. Local Abbreviation bill:=ArithmeticNeutralTraceReadback.budget.
Local Abbreviation pay:=ArithmeticNeutralSquarePrice.paid. Local Abbreviation tiny:=ArithmeticGreedyBoundedEndpoint.seed.
Local Ltac grow a:=eapply transitive;[exact a|apply height_monotone;lia].
Local Opaque iterate.
Theorem fee G v p n y len z H (trace:derives G(tr(dst v)p n y len z H)):derives G(pay(bill(sh(dst v)p)n z len v)(it 850 v)).
Proof.
 pose(end0:=and_right _ _ _ trace).
 pose(nn:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G n z)end0).
 pose(zz:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G n z)end0).
 assert(seed:derives G(Le(tiny n z)(it 133 v))).
 {rewrite(iterate_add 85 48);eapply(ArithmeticFusedZeroBinderPrice.two _ _ ArithmeticGreedyLocalPrice.seed_sub ArithmeticGreedyLocalPrice.seed_height);[exact nn|exact zz]. }
 pose(cc:=ArithmeticSourceModelWitnesses.carriers _ _ _ seed). rewrite <-(iterate_add 256 133) in cc.
 pose(gr:=ArithmeticTypedSourceSuperReplayHeight.graph G(dst v)). pose(raw:=ArithmeticTypedSourceSuperReplayHeight.syntax G(dst v)).
 pose(forms:=ArithmeticTypedSourceGreedyReplay.forms_price G(dst v)). unfold dst in gr,raw,forms;rewrite <-iterate_add in gr,raw,forms.
 pose(length:=transitive _ _ _ _ (ArithmeticNormalHistorySyntax.length_bound _ _ _ _ _ _ _ _(and_left _ _ _ trace))gr).
 assert(b:derives G(Le(bill(sh(dst v)p)n z len v)(it 717 v))).
 {rewrite(iterate_add 308 409);apply ArithmeticNeutralTraceReadback.common;intros [|[|[|[|[|[|[|[|i]]]]]]]];cbn [nth].
  - grow gr. - grow raw. - grow forms. - apply reflexive.
  - grow(and_left _ _ _ cc). - grow(and_right _ _ _ cc).
  - unfold dst in nn;grow nn. - grow length. - destruct i;apply zero. }
 apply and_intro.
 - eapply transitive with(t:=it(58+717)v);[rewrite iterate_add;exact(ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticConstructedStandardReadbackSyntax.syntax_bound_subst ArithmeticGreedyLocalPrice.syntax_height _ _ _ b)|apply height_monotone;lia].
 - eapply transitive with(t:=it(132+717)v);[rewrite iterate_add;exact(ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticConstructedStandardReadbackSyntax.normal_bound_subst ArithmeticGreedyLocalPrice.normal_height _ _ _ b)|apply height_monotone;lia].
Qed.
End ArithmeticDevelopedProjectedPrice.
Print Assumptions ArithmeticDevelopedProjectedPrice.fee.
