(** Two allocations at the same captured occurrence. The compact one reads
    retained declarations; the wide one supplies the fixed checker for
    dependent application. Their exact common ceiling is 3590. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticTypedModelSyntax ArithmeticSourceLocations ArithmeticSourceBinderOffsets
 ArithmeticSourceBetaLeafCases ArithmeticSourceBetaCommonRoom ArithmeticSourceApplicationObservations ArithmeticSourceApplicationSelection
 ArithmeticTypedSourceReadbackWindow ArithmeticProjectedSourceReserve ArithmeticProjectedBinderBudget ArithmeticProjectedBinderHeight ArithmeticOffsetOutputObserver
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedPathDeclarationFrontier
 ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetCaptured ArithmeticSourceModelWitnesses ArithmeticCapturedLowerEntry
 ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticSourceTypedEndpoint ArithmeticDomainSyntax ArithmeticSourceStageSelection.
Module ArithmeticFusedPathDeclarationAllocation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticSourceLocations.ArithmeticSourceLocations.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation limits:=ArithmeticSourceBinderOffsets.limits. Local Abbreviation source:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation radius:=ArithmeticFusedPathDeclarationSquarePrice.radius. Local Abbreviation alloc:=ArithmeticProjectedBinderBudget.allocation.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation made:=ArithmeticFusedSymbolicOffsetRoot.prepared.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation stage:=ArithmeticFusedPathDeclarationFrontier.stage.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row. Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Local Ltac field h:=first [exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h)in field a].
Local Ltac take m h law:=let a:=fresh in pose proof(m _ h)as a;rewrite law in a;exact a.
Local Opaque iterate.
Definition wide v:=iterate 2471 v.
Lemma wide_ren v f:rn f(wide v)=wide(rn f v). Proof. apply iterate_rename. Qed.
Definition budget Q Z v:=And(conditions Q)(And(conditions Z)(And(source Q v)(And(Le(iterate 3590 v)(syntax_bound Z))(Le(iterate 3590 v)(normal_bound Z))))).
Lemma budget_ren Q Z v f:rename_formula f(budget Q Z v)=budget(rename_parameters f Q)(rename_parameters f Z)(rn f v).
Proof. unfold budget;cbn [rename_formula];rewrite !conditions_rename,ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,iterate_rename;reflexivity. Qed.
Definition small G Q Z v (b:derives G(budget Q Z v)):derives G(limits Q Z v).
Proof.
 pose(s:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ b))). apply and_intro;[field b|apply and_intro;[field b|apply and_intro;[field s|apply and_intro;[field s|]]]].
 apply and_intro;eapply transitive;[apply(height_monotone 1119 3590);lia|field b|apply(height_monotone 1119 3590);lia|field b].
Qed.
Definition large G Q Z v (b:derives G(budget Q Z v)):derives G(limits Q Z(wide v)).
Proof.
 pose(s:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ b))). unfold limits,wide;rewrite <-iterate_add.
 apply and_intro;[field b|apply and_intro;[field b|apply and_intro;[eapply transitive;[field s|apply increasing]|apply and_intro;[eapply transitive;[field s|apply increasing]|field b]]]].
Qed.
Definition reserve G F T A v (a:derives G(alloc F(wide v))):derives G(radius v(dst F T A)).
Proof. pose proof(ArithmeticOffsetOutputObserver.space _ _ _ a)as w;unfold wide in w;rewrite <-iterate_add in w;exact w. Qed.
Definition compact G F T A v (a:derives G(alloc F v)):derives G(source(dst F T A)(iterate 1119 v)).
Proof.
 pose(m:=and_left _ _ _ a). pose(h:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ a)));rewrite ArithmeticProjectedBinderHeight.price_exact in h.
 apply and_intro;[exact(transitive _ _ _ _ (ArithmeticTypingOffsetSetup.original_auxiliary_capacity _ _ m)h)|exact h].
Qed.
Theorem beta G e a b c r d i k w p wa wc wt wx v q j h u z (obs:ArithmeticSourceBetaLeafCases.observations G e a b c r d i k w p wa wc wt wx v q j h u z):
 derives G(budget(at_model w)(at_model b)v).
Proof.
 pose proof(ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs)as ctx.
 pose(paid:=ArithmeticProjectedSourceReserve.beta 3590 ltac:(lia) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 destruct ctx as [mq mz incl cs cn _ _ _ _]. apply and_intro;[exact mq|apply and_intro;[exact mz|apply and_intro;[apply and_intro;assumption|exact paid]]].
Qed.
Theorem application G b e mid stop r d h C p w s mode v q j k u z (obs:ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q j k u z):
 derives G(budget(at_model mid)(at_model stop)v).
Proof.
 destruct obs as [B D V F H Z]. pose proof(ArithmeticSourceApplicationSelection.window _ _ _ _ _ _ _ _ _ _ _ _ _ 1178 ltac:(lia) B D)as w1.
 pose proof(ArithmeticSourceApplicationSelection.window _ _ _ _ _ _ _ _ _ _ _ _ _ 3668 ltac:(lia) B D)as w2. destruct B as [ce seg fund en rest rule sb gr org].
 pose proof(ArithmeticTypedSourceReadbackWindow.costs _ _ _ _ _ _ seg fund en w1 V)as sums.
 pose proof(ArithmeticProjectedSourceReserve.price 3590 3668 ltac:(lia) _ _ _ _ _ _ seg en w2 V)as paid.
 apply and_intro;[exact(ArithmeticSourceApplicationSelection.input _ _ _ fund)|apply and_intro;[exact(conditions_at _ _ _ (and_left _ _ _ en))|apply and_intro;[apply and_intro;field sums|apply and_intro;eapply transitive;[exact paid|apply ArithmeticTypedModelSyntax.syntax_cover|exact paid|apply ArithmeticTypedModelSyntax.normal_cover]]]].
Qed.
Definition methods G Q Z v (r p q:nat->term)t x h y j rounds Fs Ts As:=forall J f F T A,mv G J f->
 derives J(cfg(rename_parameters f Q)(O.rename_parameters f Fs)(rn f Ts)(rn f As)(rn f v)(ren f r))->
 derives J(source(dst(O.rename_parameters f Fs)(rn f Ts)(rn f As))(iterate 1119(rn f v)))->
 made J(rename_parameters f Q)(rename_parameters f Z)(wide(rn f v))(ren f r)F T A->
 derives J(radius(rn f v)(dst F T A))->
 stage J(rename_parameters f Q)F T A(ren f p)(ren f q)(ren f r)(rn f t)(rn f x)(rn f h)(rn f y)(rn f j)(rn f rounds).
Definition at_compact G Q Z v r p q t x h y j rounds L K Fs Ts As (paid:derives G(budget Q Z v))(small0:derives G(cfg Q Fs Ts As v r))
 (lp:derives G(frame p))(rp:derives G(frame q))(call:derives G(row Q r t x h y j))(first:derives G(next p(r 0)t(r 2)L rounds(r 5)))(second:derives G(next q(r 0)(r 4)(r 2)K rounds(r 6)))
 (use:methods G Q Z v r p q t x h y j rounds Fs Ts As):derives G(typed Z(r 0)(r 1)(r 5)(r 6)(r 9)).
Proof.
 eapply(ArithmeticFusedPathDeclarationFrontier.captured G Q Z(wide v)r p q t x h y j rounds L K(large _ _ _ _ paid)call lp rp first second).
 intros J f F T A m alloc0. rewrite wide_ren in alloc0. pose proof(m _ small0)as sr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in sr.
 eapply(use J f F T A m sr);[eapply compact;field sr|exact alloc0|eapply reserve;exact(and_left _ _ _ (fst alloc0))].
Qed.
Theorem captured G Q Z v r p q t x h y j rounds L K (paid:derives G(budget Q Z v))(lp:derives G(frame p))(rp:derives G(frame q))(call:derives G(row Q r t x h y j))
 (first:derives G(next p(r 0)t(r 2)L rounds(r 5)))(second:derives G(next q(r 0)(r 4)(r 2)K rounds(r 6)))
 (use:forall J f Fs Ts As,mv G J f->methods J(rename_parameters f Q)(rename_parameters f Z)(rn f v)(ren f r)(ren f p)(ren f q)(rn f t)(rn f x)(rn f h)(rn f y)(rn f j)(rn f rounds)Fs Ts As):
 derives G(typed Z(r 0)(r 1)(r 5)(r 6)(r 9)).
Proof.
 pose(room:=small _ _ _ _ paid). eapply(ArithmeticFusedSymbolicOffsetRoot.supply G Q Z v r t x h y j _ room call).
 intros J f Fs Ts As m made0. pose proof(m _ room)as mm;rewrite ArithmeticSourceBinderOffsets.limits_ren in mm.
 pose proof(m _ call)as rc;rewrite ArithmeticCapturedLowerEntry.row_ren in rc. pose(cfg0:=fst(ArithmeticFusedSymbolicOffsetCaptured.initial _ _ _ _ _ _ _ _ _ _ _ _ _ mm rc made0)).
 rewrite ArithmeticSourceTypedEndpoint.typed_ren. eapply(at_compact J(rename_parameters f Q)(rename_parameters f Z)(rn f v)(ren f r)(ren f p)(ren f q)(rn f t)(rn f x)(rn f h)(rn f y)(rn f j)(rn f rounds)(rn f L)(rn f K)Fs Ts As);
 [take m paid budget_ren|exact cfg0|take m lp ArithmeticParallelPassObservation.frame_rename|take m rp ArithmeticParallelPassObservation.frame_rename|exact rc|
 take m first ArithmeticTypedSourceParallelContractum.next_rename|take m second ArithmeticTypedSourceParallelContractum.next_rename|exact(use J f Fs Ts As m)].
Qed.
End ArithmeticFusedPathDeclarationAllocation.
Print Assumptions ArithmeticFusedPathDeclarationAllocation.beta.
Print Assumptions ArithmeticFusedPathDeclarationAllocation.application.
Print Assumptions ArithmeticFusedPathDeclarationAllocation.captured.
