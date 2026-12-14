(** Recover normality in the caller's actual prescribed model, using the
    tower cursor recorded when the source application fired. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticBinaryConstructors ArithmeticProjectedRawInput ArithmeticParallelPassObservation
 ArithmeticApplicationResidualCases ArithmeticRankOneApplicationCases ArithmeticFusedOuterSourceSelect ArithmeticSourceBinderOffsets ArithmeticGuardedJointCursor
 ArithmeticFusedHigherJointCapture ArithmeticFusedHigherJointTyped ArithmeticCapturedIntermediate ArithmeticGuardedCapturedNeutralNormal ArithmeticSourceModelWitnesses.
Module ArithmeticFusedHigherJointNormal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation cap:=ArithmeticApplicationResidualCases.capture. Local Abbreviation cur:=ArithmeticGuardedJointCursor.cursor. Local Abbreviation one:=(Succ Zero).
Local Abbreviation arg:=ArithmeticSourceBinderOffsets.input. Local Abbreviation work:=ArithmeticFusedOuterSourceSelect.work. Local Abbreviation room:=ArithmeticGuardedCapturedNeutralNormal.room.
Local Abbreviation lam:=(binary TLam).
Definition seen p q s (e:nat->term)n r z F U k x f a ann t i:=And (frame p)(And (frame q)(And (frame s)
 (And (cur (e 3)(e 4)(e 5)(e 6)n k f a)(And (Eq k(Succ i))(And (Eq f(lam ann t))(cap p q s n r z F U k x f a)))))).
Lemma seen_ren p q s e n r z F U k x f a ann t i g:rename_formula g (seen p q s e n r z F U k x f a ann t i)=
 seen (ren g p)(ren g q)(ren g s)(ren g e)(rn g n)(rn g r)(rn g z)(rn g F)(rn g U)(rn g k)(rn g x)(rn g f)(rn g a)(rn g ann)(rn g t)(rn g i).
Proof. unfold seen;cbn [rename_formula];rewrite !frame_rename,ArithmeticGuardedJointCursor.cursor_ren,binary_rename,ArithmeticRankOneApplicationCases.capture_ren;reflexivity. Qed.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let x:=constr:(and_right _ _ _ h) in field x].
Local Ltac lift m h name law:=pose proof (m _ h) as name;rewrite law in name.
Theorem normal G P p q s e v n D A C r z F U k x f a ann t i ca av cb (mp:derives G (conditions P))(place:derives G (room P v n z))
 (run:derives G (seen p q s e n r z F U k x f a ann t i))(sf:sc G n f)(sa:sc G n a)
 (src:derives G (arg P n D U A ca av))(low:derives G (Le av one))(row:derives G (work true P n D A t C cb)):derives G (nf P n z).
Proof.
 eapply (ArithmeticGuardedJointCursor.open_cursor G (e 3)(e 4)(e 5)(e 6)n k f a);[field run|].
 intros J g m j w funds;rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
 lift m run h seen_ren;lift m src arg0 ArithmeticSourceBinderOffsets.input_ren;lift m row typed ArithmeticFusedOuterSourceSelect.work_ren.
 lift m mp model0 conditions_rename;lift m place sizes ArithmeticGuardedCapturedNeutralNormal.room_ren.
 pose (u:=fun l=>nth l [rn g (e 3);rn g (e 4);rn g (e 5);rn g (e 6);j;w;rn g n;rn g k;rn g f;rn g a;rn g F;rn g U;rn g x;rn g z;rn g ann;rn g t;Zero;rn g i;rn g r] Zero).
 assert (cx:derives J (ArithmeticFusedHigherJointCapture.capture (ren g p)(ren g q)(ren g s)u)).
 { unfold ArithmeticFusedHigherJointCapture.capture,u;cbn [nth];repeat first [exact funds|field h|apply and_intro]. }
 eapply (ArithmeticFusedHigherJointTyped.fresh J (rename_parameters g P)(ren g p)(ren g q)(ren g s)u (rn g D)(rn g A)(rn g C)(rn g ca)(rn g av)(rn g cb) _ model0 cx);
 [exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sf)|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sa)|exact arg0|exact (m _ low)|exact typed|].
 intros K l N more mn nz;rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
 lift more model0 mj conditions_rename;lift more sizes lim ArithmeticGuardedCapturedNeutralNormal.room_ren.
 eapply (ArithmeticCapturedIntermediate.normal K N (rename_parameters l (rename_parameters g P))(rn l(rn g v)));[exact mn|exact mj|field lim|field lim|field lim|field lim|exact nz].
Qed.
End ArithmeticFusedHigherJointNormal.
Print Assumptions ArithmeticFusedHigherJointNormal.normal.
