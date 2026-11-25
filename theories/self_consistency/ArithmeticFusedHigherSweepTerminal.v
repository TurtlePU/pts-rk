(** Construct the normal result of an actual one-digit suffix directly from
    the typed normal body and a terminal operand of domain grade at most one. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryProgram
 ArithmeticHereditaryFacts ArithmeticFusedOuterSourceSelect ArithmeticFusedHigherRankTwoReturn ArithmeticFusedHigherReturnValue ArithmeticFusedHigherReturnCost
 ArithmeticFusedHigherSweepWorker ArithmeticFusedZeroFrameWitnesses ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax
 ArithmeticProjectedRawInput ArithmeticSourceBinderOffsets ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram ArithmeticFactTransport ArithmeticTermTowerBounds
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticTypedModelSyntax ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticGreedyReturningApplication ArithmeticFusedOuterSourcePass ArithmeticApplicationResidualCases ArithmeticBinaryConstructors.
Module ArithmeticFusedHigherSweepTerminal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation one:=(Succ Zero).
Local Abbreviation sub:=ArithmeticParallelPassViewSyntax.contracted. Local Abbreviation cap:=ArithmeticApplicationResidualCases.capture. Local Abbreviation lam:=(binary TLam).
Local Abbreviation arg:=ArithmeticSourceBinderOffsets.input. Local Abbreviation work:=ArithmeticFusedOuterSourceSelect.work. Local Abbreviation room:=ArithmeticFusedHigherReturnCost.room.
Local Opaque ArithmeticTermTowerBounds.iterate.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in field a].
Local Ltac moved m h name law:=pose proof (m _ h) as name;rewrite law in name.
Definition result G N p s n D ann t C y c x a z B (mn:derives G (conditions N))(pm:derives G (frame p))(sm:derives G (frame s))(scope:sc G n x)
 (tb:derives G (nf N (Succ n)t))(nu:derives G (nf N n y))(edge:derives G (actual s n x y))(old:derives G (sub p t x a))(tail:derives G (actual p n a z))
 (out:derives G (ArithmeticFusedHigherReturnValue.result N B one n D ann t C y c)):derives G (nf N n z).
Proof.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact out];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
 match goal with |-derives (?F::?ctx) _=>pose (move:=ArithmeticFusedZeroFrameWitnesses.raised 2 B G F);pose (rows:=and_left _ _ _ (here ctx F)) end.
 moved move mn mm conditions_rename;moved move pm m1 frame_rename;moved move sm m2 frame_rename.
 moved move tb t0 ArithmeticHereditaryNormalSyntax.normal_rename;moved move nu nu0 ArithmeticHereditaryNormalSyntax.normal_rename.
 moved move old r0 ArithmeticParallelPassViewSyntax.contracted_rename;moved move edge e0 actual_rename;moved move tail e1 actual_rename.
 pose (eq:=ArithmeticFusedHigherSweepWorker.agree _ _ _ _ _ _ _ _ _ _ (Var 1) mm m1 m2 (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ move scope)t0 nu0 e0 r0 e1 ltac:(field rows)).
 eapply ArithmeticFactTransport.transport;[|apply (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rows))))];split;[apply eq_reflexivity|split;[apply symmetry;exact eq|exact tt]].
Defined.
Definition funded G P N p s n D A t C y ca av cb x a z v (mp:derives G (conditions P))(fund:derives G (room N v))(bs:derives G (Le (syntax_bound P)v))(bn:derives G (Le (normal_bound P)v))
 (src:derives G (arg P n D y A ca av))(low:derives G (Le av one))(rows:derives G (work true P n D A t C cb))
 (pm:derives G (frame p))(sm:derives G (frame s))(scope:sc G n x)(edge:derives G (actual s n x y))(old:derives G (sub p t x a))(tail:derives G (actual p n a z)):derives G (nf N n z).
Proof.
 assert (up:derives G (ArithmeticTypedSourceTransfer.includes P N)).
 { apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mp|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;field fund|apply and_intro]];eapply transitive;
   [exact bs|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|field fund]|exact bn|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|field fund]]. }
 pose (lift:=fun k x (d:derives G (nf P k x))=>ArithmeticTypedSourceTransfer.auxiliary G P N ArithmeticNormalizedProgram.Normal [k;x] up d).
 eapply result;[field fund|exact pm|exact sm|exact scope|apply lift;field rows|apply lift;field (and_left _ _ _ src)|exact edge|exact old|exact tail|].
 exact (ArithmeticFusedHigherRankTwoReturn.run G P N n D A y ca av t C cb v mp fund bs bn src low rows).
Defined.
Definition fresh G P p s n D A t C y ca av cb x a z goal (mp:derives G (conditions P))(src:derives G (arg P n D y A ca av))(low:derives G (Le av one))(rows:derives G (work true P n D A t C cb))
 (pm:derives G (frame p))(sm:derives G (frame s))(scope:sc G n x)(edge:derives G (actual s n x y))(old:derives G (sub p t x a))(tail:derives G (actual p n a z))
 (use:forall J f N,mv G J f->derives J (conditions N)->derives J (nf N (rn f n)(rn f z))->derives J (rename_formula f goal)):derives G goal.
Proof.
 pose (v:=Add (syntax_bound P)(normal_bound P)).
 eapply (ArithmeticSourceModelWitnesses.with_model G (it 10000 v));intros J f R L T E move _ _ _ _ m.
 rewrite ArithmeticTermTowerBounds.iterate_rename in m;pose (N:=ArithmeticTypedModelSyntax.instance (it 10000(rn f v))R L T E);fold N in m.
 moved move mp mp0 conditions_rename;moved move src i0 ArithmeticSourceBinderOffsets.input_ren;moved move rows r0 ArithmeticFusedOuterSourceSelect.work_ren.
 moved move pm p0 frame_rename;moved move sm s0 frame_rename;moved move edge e0 actual_rename;moved move tail t0 actual_rename;moved move old a0 ArithmeticParallelPassViewSyntax.contracted_rename.
 apply (use J f N move m);eapply (funded J (rename_parameters f P) N (ren f p)(ren f s)(rn f n)(rn f D)(rn f A)(rn f t)(rn f C)(rn f y)(rn f ca)(rn f av)(rn f cb)(rn f x)(rn f a)(rn f z)(rn f v)).
 - exact mp0.
 - apply and_intro;[exact m|apply and_intro;[apply ArithmeticTypedModelSyntax.syntax_cover|apply and_intro;[apply reflexive|apply ArithmeticTypedModelSyntax.normal_cover]]].
 - apply ArithmeticAdditionCancellation.extend_right.
 - apply ArithmeticDigitBounds.extend_left.
 - exact i0.
 - exact (move _ low).
 - exact r0.
 - exact p0.
 - exact s0.
 - exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ move scope).
 - exact e0.
 - exact a0.
 - exact t0.
Defined.
Definition body G p f x a ann t (head:derives G (Eq f (lam ann t)))(edge:derives G (ArithmeticParallelPassViewSyntax.beta p f x a)):derives G (sub p t x a).
Proof.
 eapply ArithmeticGreedyReturningApplication.open_beta;[exact edge|];intros J g A b m hf raw;rewrite ArithmeticParallelPassViewSyntax.contracted_rename.
 pose proof (m _ head) as hd;cbn [rename_formula] in hd;rewrite ArithmeticBinaryConstructors.binary_rename in hd.
 eapply ArithmeticFactTransport.transport;[|exact raw];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply ArithmeticBinaryConstructors.binary_second;eapply transitivity;[apply symmetry;exact hf|exact hd]|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Theorem captured G P p q s n D A t C V ca av cb k x f a z F r ann goal
 (mp:derives G (conditions P))(src:derives G (arg P n D V A ca av))(low:derives G (Le av one))(rows:derives G (work true P n D A t C cb))
 (pm:derives G (frame p))(sm:derives G (frame s))(scope:sc G n a)(head:derives G (Eq f (lam ann t)))(unit:derives G (Eq k one))(run:derives G (cap p q s n r z F V k x f a))
 (use:forall J g N,mv G J g->derives J (conditions N)->derives J (nf N (rn g n)(rn g z))->derives J (rename_formula g goal)):derives G goal.
Proof.
 pose (history:=and_right _ _ _ (and_right _ _ _ run)).
 eapply (fresh G P p s n D A t C V ca av cb a x z goal mp src low rows pm sm scope);
 [eapply ArithmeticFusedOuterSourcePass.pass;[exact unit|exact (and_right _ _ _ (and_right _ _ _ history))]|eapply body;[exact head|exact (and_left _ _ _ (and_right _ _ _ run))]|eapply ArithmeticFusedOuterSourcePass.pass;[exact unit|exact (and_left _ _ _ history)]|exact use].
Qed.
End ArithmeticFusedHigherSweepTerminal.
Print Assumptions ArithmeticFusedHigherSweepTerminal.captured.
