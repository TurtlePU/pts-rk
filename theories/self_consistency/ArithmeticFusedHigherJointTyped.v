(** The lower worker used by a positive captured suffix is obtained from
    the typed literal argument and its source body at domain grade at most one. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticNormalizedProgram ArithmeticTypedSourceTransfer
 ArithmeticHereditaryProgram ArithmeticFusedOuterSourceSelect ArithmeticSourceBinderOffsets ArithmeticFusedHigherRankTwoReturn ArithmeticFusedHigherReturnCost
 ArithmeticFusedHigherReturnValue ArithmeticFusedHigherJointCapture ArithmeticProjectedRawInput ArithmeticParallelPassObservation ArithmeticFusedZeroFrameWitnesses
 ArithmeticTermTowerBounds ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticTypedModelSyntax ArithmeticAdditionCancellation ArithmeticDigitBounds.
Module ArithmeticFusedHigherJointTyped.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move. Local Abbreviation one:=(Succ Zero). Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation capture:=ArithmeticFusedHigherJointCapture.capture. Local Abbreviation room:=ArithmeticFusedHigherReturnCost.room.
Local Abbreviation arg:=ArithmeticSourceBinderOffsets.input. Local Abbreviation work:=ArithmeticFusedOuterSourceSelect.work.
Local Opaque ArithmeticTermTowerBounds.iterate.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let x:=constr:(and_right _ _ _ h) in field x].
Local Ltac moved m h name rule:=pose proof (m _ h) as name;rewrite rule in name.
Definition returned (p:nat->term) t i:=match i with 16=>t|_=>p i end.
Definition result G N p q s v D A C c B (mn:derives G (conditions N))(run:derives G (capture p q s v))
 (sf:sc G (v 6)(v 8))(sa:sc G (v 6)(v 9))(nt:derives G (nf N (Succ(v 6))(v 15)))(nu:derives G (nf N (v 6)(v 11)))
 (out:derives G (ArithmeticFusedHigherReturnValue.result N B one (v 6) D A (v 15) C (v 11) c)):derives G (nf N (v 6)(v 13)).
Proof.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact out];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
 match goal with |-derives (?F::?ctx) _=>pose (m:=ArithmeticFusedZeroFrameWitnesses.raised 2 B G F);pose (rows:=and_left _ _ _ (here ctx F)) end.
 pose (g:=fun i=>2+i);pose (P:=returned (ren g v)(Var 1)).
 moved m mn mm conditions_rename;moved m run h ArithmeticFusedHigherJointCapture.capture_ren.
 moved m nt b0 ArithmeticHereditaryNormalSyntax.normal_rename;moved m nu a0 ArithmeticHereditaryNormalSyntax.normal_rename.
 match goal with |-derives ?J _=>assert (d:derives J (ArithmeticFusedHigherJointCapture.data (rename_parameters g N)(ren g p)(ren g q)(ren g s)P)) end.
 { apply and_intro;[exact h|apply and_intro;[exact mm|apply and_intro;[exact b0|apply and_intro;[exact a0|field rows]]]]. }
 pose (eq:=ArithmeticFusedHigherJointCapture.agree _ (rename_parameters g N)(ren g p)(ren g q)(ren g s) P d
 (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sf)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sa)).
 eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rows))))].
 split;[apply eq_reflexivity|split;[apply symmetry;exact eq|exact tt]].
Defined.
Definition funded G P N p q s v D A C a av c b (mp:derives G (conditions P))(fund:derives G (room N b))
 (bs:derives G (Le (syntax_bound P)b))(bn:derives G (Le (normal_bound P)b))(run:derives G (capture p q s v))(sf:sc G (v 6)(v 8))(sa:sc G (v 6)(v 9))
 (src:derives G (arg P (v 6)D(v 11)A a av))(low:derives G (Le av one))(row:derives G (work true P (v 6)D A(v 15)C c)):derives G (nf N (v 6)(v 13)).
Proof.
 assert (up:derives G (ArithmeticTypedSourceTransfer.includes P N)).
 { apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mp|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;field fund|apply and_intro]];eapply transitive;
 [exact bs|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|field fund]|exact bn|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|field fund]]. }
 pose (lift:=fun k x (d:derives G (nf P k x))=>ArithmeticTypedSourceTransfer.auxiliary G P N ArithmeticNormalizedProgram.Normal [k;x] up d).
 eapply result;[field fund|exact run|exact sf|exact sa|apply lift;field row|apply lift;field (and_left _ _ _ src)|].
 exact (ArithmeticFusedHigherRankTwoReturn.run G P N (v 6)D A(v 11)a av(v 15)C c b mp fund bs bn src low row).
Defined.
Theorem fresh G P p q s v D A C a av c Z (mp:derives G (conditions P))(run:derives G (capture p q s v))(sf:sc G (v 6)(v 8))(sa:sc G (v 6)(v 9))
 (src:derives G (arg P (v 6)D(v 11)A a av))(low:derives G (Le av one))(row:derives G (work true P (v 6)D A(v 15)C c))
 (use:forall J f N,mv G J f->derives J (conditions N)->derives J (nf N (rn f(v 6))(rn f(v 13)))->derives J (rename_formula f Z)):derives G Z.
Proof.
 pose (b:=Add (syntax_bound P)(normal_bound P)).
 eapply (ArithmeticSourceModelWitnesses.with_model G (it 10000 b));intros J f R L T E m _ _ _ _ chosen.
 rewrite ArithmeticTermTowerBounds.iterate_rename in chosen;pose (N:=ArithmeticTypedModelSyntax.instance (it 10000(rn f b))R L T E);fold N in chosen.
 moved m mp mp0 conditions_rename;moved m run h ArithmeticFusedHigherJointCapture.capture_ren;moved m src a0 ArithmeticSourceBinderOffsets.input_ren;moved m row r0 ArithmeticFusedOuterSourceSelect.work_ren.
 apply (use J f N m chosen);eapply (funded J (rename_parameters f P) N (ren f p)(ren f q)(ren f s)(ren f v)(rn f D)(rn f A)(rn f C)(rn f a)(rn f av)(rn f c)(rn f b)).
 - exact mp0.
 - apply and_intro;[exact chosen|apply and_intro;[apply ArithmeticTypedModelSyntax.syntax_cover|apply and_intro;[apply reflexive|apply ArithmeticTypedModelSyntax.normal_cover]]].
 - apply ArithmeticAdditionCancellation.extend_right.
 - apply ArithmeticDigitBounds.extend_left.
 - exact h.
 - exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sf).
 - exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sa).
 - exact a0.
 - exact (m _ low).
 - exact r0.
Qed.
End ArithmeticFusedHigherJointTyped.
Print Assumptions ArithmeticFusedHigherJointTyped.fresh.
