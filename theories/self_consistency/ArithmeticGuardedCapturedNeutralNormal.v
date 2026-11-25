(** Normality of the actual short return when the terminal argument is
    neutral. The lambda at firing and the argument at firing may both
    still reduce. The original fixed destination receives the Normal row. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticTypedEnvironmentSyntax
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticSourceModelWitnesses ArithmeticFusedCompactVariableOrigin ArithmeticFusedHigherNeutralLambda
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticTermTowerBounds ArithmeticFusedZeroFrameWitnesses ArithmeticRankOneApplicationCases
 ArithmeticApplicationResidualCases ArithmeticParallelPassEffect ArithmeticParallelPassObservation ArithmeticApplicationHistoryGuard ArithmeticProjectedRawInput
 ArithmeticCapturedIntermediate ArithmeticGuardedShortCapture.
Module ArithmeticGuardedCapturedNeutralNormal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term. Local Abbreviation rf:=rename_formula. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation cap:=ArithmeticApplicationResidualCases.capture. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation two:=(Succ(Succ Zero)).
Local Opaque it.
Definition room P w n z:=And (Le (it 3413 w)(syntax_bound P))(And (Le (it 3413 w)(normal_bound P))(And (Le n (it 301 w))(Le z (it 301 w)))).
Lemma room_ren P w n z g:rf g (room P w n z)=room (rename_parameters g P)(rn g w)(rn g n)(rn g z).
Proof. unfold room;cbn [rf rename_formula];rewrite !ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Definition data P p q s w n D r z F U k x f a A B:=And (conditions P)(And (frame p)(And (frame q)(And (frame s)
 (And (cap p q s n r z F U k x f a)(And (Le r two)(And (typed P n D F (pi A B))(And (typed P n D U A)(And (Not(lambda U))(room P w n z))))))))).
Lemma data_ren P p q s w n D r z F U k x f a A B g:rf g (data P p q s w n D r z F U k x f a A B)=
 data (rename_parameters g P)(ren g p)(ren g q)(ren g s)(rn g w)(rn g n)(rn g D)(rn g r)(rn g z)(rn g F)(rn g U)(rn g k)(rn g x)(rn g f)(rn g a)(rn g A)(rn g B).
Proof. unfold data,Not;cbn [rf rename_formula];rewrite conditions_rename,!frame_rename,ArithmeticRankOneApplicationCases.capture_ren,!ArithmeticFusedCompactVariableOrigin.typed_ren,
 ArithmeticBinaryConstructors.binary_rename,ArithmeticTypedEnvironmentSyntax.lambda_rename,room_ren;reflexivity. Qed.
Local Ltac get h:=first [exact h|let a:=constr:(and_left _ _ _ h) in get a|let b:=constr:(and_right _ _ _ h) in get b].
Definition at_head G P p q s w n D r z F U k x f a A B ann t (d:derives G (data P p q s w n D r z F U k x f a A B))
 (head:derives G (Eq F(lam ann t)))(sf:sc G n f)(sa:sc G n a)(sx:sc G n x):derives G (nf P n z).
Proof.
 assert (typedF:derives G (typed P n D F (pi A B))) by (get d).
 assert (lam0:derives G (typed P n D (lam ann t)(pi A B))).
 { apply and_intro;eapply ArithmeticFactTransport.transport;[|eapply and_left;exact typedF| |eapply and_right;exact typedF];repeat first [split|apply eq_reflexivity|exact head|exact tt]. }
 eapply (ArithmeticFusedHigherNeutralLambda.choose G P n D ann t A B U);[get d|eapply and_right;exact lam0|eapply and_left;exact lam0|get d|get d|get d|].
 intros J g N v move mn raw valid;rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
 pose proof (move _ d) as j;rewrite data_ren in j. pose proof (move _ head) as e;cbn [rf rename_formula] in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
 pose proof (ArithmeticGuardedShortCapture.agree J N (ren g p)(ren g q)(ren g s)(syntax_bound N)(syntax_table N)
 (rn g n)(rn g r)(rn g z)(rn g F)(rn g U)(rn g k)(rn g x)(rn g f)(rn g a)(rn g ann)(rn g t)v ltac:(get j) ltac:(get j) ltac:(get j) mn (original_model _ _ mn)
 ltac:(get j) ltac:(get j) e raw valid (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ move sf)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ move sa)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ move sx)) as same.
 eapply (ArithmeticCapturedIntermediate.normal J N (rename_parameters g P)(rn g w));[exact mn|get j|get j|get j|get j|get j|].
 eapply ArithmeticFactTransport.transport;[|exact valid];repeat first [split|apply eq_reflexivity|exact same|exact tt].
Qed.
Theorem normal G P p q s w n D r z F U k x f a A B (d:derives G (data P p q s w n D r z F U k x f a A B))
 (sf:sc G n f)(sa:sc G n a)(sx:sc G n x):derives G (nf P n z).
Proof.
 assert (row:derives G (cap p q s n r z F U k x f a)) by (get d).
 pose (parts:=and_right _ _ _ (and_right _ _ _ row));pose (observed:=and_left _ _ _ (and_right _ _ _ parts)).
 pose (ret:=ArithmeticParallelPassEffect.lambda_beta _ _ _ _ _ (and_left _ _ _ (and_right _ _ _ row))).
 pose proof (ArithmeticApplicationHistoryGuard.prefix G q n f F k ltac:(get d) observed ret) as ended.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact ended];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
 match goal with |-derives (?a0::?J) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 2 G F a0) end.
 pose (g:=fun i=>2+i);pose proof (m _ d) as j;rewrite data_ren in j.
 eapply (at_head _ _ (ren g p)(ren g q)(ren g s) _ _ _ _ _ _ _ _ _ _ _ _ _ (Var 1)(Var 0) j);[apply here|
 exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sf)|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sa)|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sx)].
Qed.
End ArithmeticGuardedCapturedNeutralNormal.
Print Assumptions ArithmeticGuardedCapturedNeutralNormal.normal.
