(** A timed captured return has a normal subject at any grade when the
    terminal argument is neutral. Its lambda body is recovered from the
    terminal function typing and its actual remaining operand histories. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticTypedEnvironmentSyntax
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticSourceModelWitnesses ArithmeticFusedCompactVariableOrigin ArithmeticFusedHigherNeutralLambda
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticTermTowerBounds ArithmeticFusedZeroFrameWitnesses ArithmeticRankOneApplicationCases
 ArithmeticApplicationResidualCases ArithmeticParallelPassEffect ArithmeticParallelPassObservation ArithmeticApplicationHistoryGuard ArithmeticProjectedRawInput
 ArithmeticCapturedIntermediate ArithmeticGuardedSubstitutionSweep ArithmeticGuardedCapturedNeutralNormal ArithmeticGuardedJointCursor ArithmeticGuardedJointCapture.
Module ArithmeticGuardedJointNeutralNormal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term. Local Abbreviation rf:=rename_formula. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation cap:=ArithmeticApplicationResidualCases.capture. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Opaque it.
Local Abbreviation room:=ArithmeticGuardedCapturedNeutralNormal.room.
Local Abbreviation cur:=ArithmeticGuardedJointCursor.cursor.
Definition data P p q s (e:nat->term) w n D r z F U k x f a A B:=And (conditions P)(And (frame p)(And (frame q)(And (frame s)
 (And (cap p q s n r z F U k x f a)(And (cur (e 3)(e 4)(e 5)(e 6)n k f a)(And (typed P n D F (pi A B))(And (typed P n D U A)(And (Not(lambda U))(room P w n z))))))))).
Lemma data_ren P p q s e w n D r z F U k x f a A B g:rf g (data P p q s e w n D r z F U k x f a A B)=
 data (rename_parameters g P)(ren g p)(ren g q)(ren g s)(ren g e)(rn g w)(rn g n)(rn g D)(rn g r)(rn g z)(rn g F)(rn g U)(rn g k)(rn g x)(rn g f)(rn g a)(rn g A)(rn g B).
Proof. unfold data,Not;cbn [rf rename_formula];rewrite conditions_rename,!frame_rename,ArithmeticRankOneApplicationCases.capture_ren,ArithmeticGuardedJointCursor.cursor_ren,!ArithmeticFusedCompactVariableOrigin.typed_ren,
 ArithmeticBinaryConstructors.binary_rename,ArithmeticTypedEnvironmentSyntax.lambda_rename,ArithmeticGuardedCapturedNeutralNormal.room_ren;reflexivity. Qed.
Local Ltac get h:=first [exact h|let a:=constr:(and_left _ _ _ h) in get a|let b:=constr:(and_right _ _ _ h) in get b].
Definition at_head G P p q s e w n D r z F U k x f a A B ann t (d:derives G (data P p q s e w n D r z F U k x f a A B))
 (head:derives G (Eq F(lam ann t)))(sf:sc G n f)(sa:sc G n a):derives G (nf P n z).
Proof.
 assert (typedF:derives G (typed P n D F (pi A B))) by (get d).
 assert (lam0:derives G (typed P n D (lam ann t)(pi A B))).
 { apply and_intro;eapply ArithmeticFactTransport.transport;[|eapply and_left;exact typedF| |eapply and_right;exact typedF];repeat first [split|apply eq_reflexivity|exact head|exact tt]. }
 eapply (ArithmeticFusedHigherNeutralLambda.choose G P n D ann t A B U);[get d|eapply and_right;exact lam0|eapply and_left;exact lam0|get d|get d|get d|].
 intros J g N v move mn raw valid;rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
 pose proof (move _ d) as j;rewrite data_ren in j. pose proof (move _ head) as e0;cbn [rf rename_formula] in e0;rewrite ArithmeticBinaryConstructors.binary_rename in e0.
 assert (paid:derives J (cur (rn g(e 3))(rn g(e 4))(rn g(e 5))(rn g(e 6))(rn g n)(rn g k)(rn g f)(rn g a))) by (get j).
 eapply (ArithmeticGuardedJointCursor.open_cursor J _ _ _ _ _ _ _ _ _ paid);intros K0 l more idx sz sz0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
 pose proof (more _ j) as src;rewrite data_ren in src. pose proof (more _ e0) as sh;cbn [rename_formula] in sh;rewrite ArithmeticBinaryConstructors.binary_rename in sh.
 pose proof (more _ mn) as nm;rewrite conditions_rename in nm.
 pose proof (more _ raw) as fin;rewrite ArithmeticCheckerFacts.fact_rename in fin.
 pose proof (more _ valid) as nv;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nv.
 pose (args:=fun i=>nth i [rn l(rn g(e 3));rn l(rn g(e 4));rn l(rn g(e 5));rn l(rn g(e 6));idx;sz;rn l(rn g n);rn l(rn g k);
 rn l(rn g f);rn l(rn g a);rn l(rn g F);rn l(rn g U);rn l(rn g x);rn l(rn g z);rn l(rn g ann);rn l(rn g t);rn l v] Zero).
 assert (cx:derives K0 (ArithmeticGuardedJointCapture.data (rename_parameters l N)(ren l(ren g p))(ren l(ren g q))(ren l(ren g s))args)).
 { unfold ArithmeticGuardedJointCapture.data,args;cbn [nth];repeat first [exact nm|exact fin|exact nv|exact sh|exact sz0|get src|apply and_intro]. }
 pose (same:=ArithmeticGuardedJointCapture.agree K0 (rename_parameters l N)(ren l(ren g p))(ren l(ren g q))(ren l(ren g s))args cx
 (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ move sf))
 (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ move sa))).
 eapply (ArithmeticCapturedIntermediate.normal K0 (rename_parameters l N)(rename_parameters l(rename_parameters g P))(rn l(rn g w)));[exact nm|get src|get src|get src|get src|get src|].
 eapply ArithmeticFactTransport.transport;[|exact nv];repeat first [split|apply eq_reflexivity|exact (ArithmeticEquality.symmetry _ _ _ same)|exact tt].
Qed.
Theorem normal G P p q s e w n D r z F U k x f a A B (d:derives G (data P p q s e w n D r z F U k x f a A B))
 (sf:sc G n f)(sa:sc G n a):derives G (nf P n z).
Proof.
 assert (row:derives G (cap p q s n r z F U k x f a)) by (get d).
 pose (parts:=and_right _ _ _ (and_right _ _ _ row));pose (observed:=and_left _ _ _ (and_right _ _ _ parts)).
 pose (ret:=ArithmeticParallelPassEffect.lambda_beta _ _ _ _ _ (and_left _ _ _ (and_right _ _ _ row))).
 pose proof (ArithmeticApplicationHistoryGuard.prefix G q n f F k ltac:(get d) observed ret) as ended.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact ended];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
 match goal with |-derives (?a0::?J) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 2 G F a0) end.
 pose (g:=fun i=>2+i);pose proof (m _ d) as j;rewrite data_ren in j.
 eapply (at_head _ _ (ren g p)(ren g q)(ren g s)(ren g e) _ _ _ _ _ _ _ _ _ _ _ _ _ (Var 1)(Var 0) j);[apply here|
 exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sf)|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sa)].
Qed.
End ArithmeticGuardedJointNeutralNormal.
Print Assumptions ArithmeticGuardedJointNeutralNormal.normal.
