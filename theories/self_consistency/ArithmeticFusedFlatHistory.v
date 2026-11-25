(** Each computed functional endpoint reinstates the previous compact
    history and its next comparison data in the original observer. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticBoundedClauseSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticNormalizedProgram ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticSupportedLiftResult ArithmeticFusedSpineReplay ArithmeticFusedSpineContinue ArithmeticFusedSpineExtension ArithmeticFusedSpineImages ArithmeticFusedZeroVisibleBudget
 ArithmeticFusedFlatNext ArithmeticFusedFlatOrigin ArithmeticFusedFlatCall ArithmeticFusedFlatPair ArithmeticFusedFlatFuture ArithmeticFusedObservedReturn ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameActions.
Module ArithmeticFusedFlatHistory.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation rn:=rename_term.
Local Abbreviation mvf:=ArithmeticFusedFlatPair.move.
Local Abbreviation previous:=ArithmeticFusedSpineReplay.history.
Local Abbreviation room:=ArithmeticFusedSpineReplay.resources.
Local Abbreviation tails:=ArithmeticFusedFlatOrigin.tails.
Local Abbreviation accepts:=ArithmeticFusedFlatOrigin.accepts.
Local Abbreviation next:=ArithmeticFusedFlatNext.next.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Lemma tails_ren O Q k C n D t T j V a g:rename_formula g (tails O Q k C n D t T j V a)=tails (rename_parameters g O)(rename_parameters g Q)(rn g k)(rn g C)(rn g n)(rn g D)(rn g t)(rn g T)(rn g j)(rn g V)(rn g a).
Proof. unfold tails,BEx;cbn [rename_formula rename_term lift_rename];rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedObservedReturn.origin_ren,!parameters_shift,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma accepts_ren O Q k C n D t T j x V g:rename_formula g (accepts O Q k C n D t T j x V)=accepts (rename_parameters g O)(rename_parameters g Q)(rn g k)(rn g C)(rn g n)(rn g D)(rn g t)(rn g T)(rn g j)(rn g x)(rn g V).
Proof. unfold accepts;rewrite ArithmeticBoundedClauseSyntax.all_block_rename;cbn [rename_formula];rewrite tails_ren,!up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition offers O K Q k C n D E t T j x V:=alls 2 x (Imp (Eq (up 2 x)(lam (Var 1)(Var 0))) (next (up_parameters 2 O)(up_parameters 2 K)(up_parameters 2 Q)(up 2 k)(up 2 C)(up 2 n)(up 2 D)(up 2 E)(up 2 t)(up 2 T)(up 2 j)(Var 1)(Var 0)(up 2 V))).
Definition all G O K S Q z n k C D E t T j x V (R:derives G (room O K S z)) (H:derives G (previous O K S z n k C E t T x V))
 (A:derives G (accepts O Q k C n D t T j x V)):derives G (offers O K Q k C n D E t T j x V).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?A0::?ctx) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 2 x G A0) end.
 eapply (ArithmeticFusedFlatNext.resume _ (up_parameters 2 O)(up_parameters 2 K)(up_parameters 2 S)(up_parameters 2 Q)(up 2 z)(up 2 n)(up 2 k)(up 2 C)(up 2 D)(up 2 E)(up 2 t)(up 2 T)(up 2 j)(up 2 x)(up 2 V)(Var 1)(Var 0));
 [pose proof (mv _ R) as r;rewrite ArithmeticFusedSpineContinue.replay_ren in r;exact r|pose proof (mv _ H) as h;rewrite ArithmeticFusedFlatNext.history_ren in h;exact h|
 pose proof (mv _ A) as a;rewrite accepts_ren in a;exact a|apply here].
Qed.
Definition visible O m:=Add m (normal_bound O).
Definition base O K m (f:nat->term):=And (typing O (Succ(f 0))(f 1)(f 10)(f 11)) (And (nf O (Succ(f 0))(f 10))
 (And (ArithmeticFusedSpineExtension.state K (f 2)(Succ(f 0))(ext (f 4)(f 6))) (And (ArithmeticFusedSpineImages.images K (Succ(f 0))(ext (f 4)(f 6)))
 (And (Le (f 2) m) (And (Le (Succ(f 0)) m) (Le (ext (f 4)(f 6)) m)))))).
Lemma base_ren O K m f g:rename_formula g (base O K m f)=base (rename_parameters g O)(rename_parameters g K)(rn g m)(mvf g f).
Proof. unfold base,ArithmeticFusedSpineExtension.state;cbn [rename_formula];rewrite typing_rename,ArithmeticHereditaryNormalSyntax.normal_rename,scoped_rename,ArithmeticHereditaryNormalSyntax.environment_rename,ArithmeticFusedSpineImages.images_ren,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition history G O K S m f x V (H:derives G (base O K m f)) (R:derives G (ArithmeticFusedFlatPair.flat S f x V)):
 derives G (previous O K S (visible O m)(f 2)(Succ(f 0))(f 1)(ext (f 4)(f 6))(f 10)(f 11) x V).
Proof. unfold previous;do 4 (apply and_intro;[get H|]);apply and_intro;[|exact R].
 assert (ty:derives G (typing O (Succ(f 0))(f 1)(f 10)(f 11))) by (get H).
 unfold ArithmeticFusedZeroVisibleBudget.fields,visible;do 3 (apply and_intro;[eapply transitive;[get H|apply ArithmeticAdditionCancellation.extend_right]|]);apply and_intro.
 - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G (normal_table O)(Succ(normal_bound O))(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)[Succ(f 0);f 1;f 10;f 11] 2 ty)|apply ArithmeticDigitBounds.extend_left].
 - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G (normal_table O)(Succ(normal_bound O))(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)[Succ(f 0);f 1;f 10;f 11] 3 ty)|apply ArithmeticDigitBounds.extend_left].
Qed.
Definition outcome O K F N f ann j:=exists_block 2 (width F) (And (ArithmeticFusedFlatCall.validated (up_parameters 2 O)(up_family 2 F)(up_parameters 2 N)(mvf (fun i=>2+i) f)(up 2 ann)(up 2 j)(Var 1)(Var 0))
 (offers (up_parameters 2 O)(up_parameters 2 K)(up_parameters 2 (destination F))(Succ(up 2 (f 0)))(up 2(f 1))(up 2(f 2))(up 2(f 3))(ext (up 2(f 4))(up 2(f 6)))(up 2(f 10))(up 2(f 11))(up 2 j)(Var 1)(Var 0))).
Theorem attach G O K F N m f ann j (M:derives G (base O K m f)) (R:derives G (room O K (terminal F)(visible O m)))
 (A:derives G (ArithmeticFusedFlatCall.result O F N f ann j)):derives G (outcome O K F N f ann j).
Proof. unfold outcome;eapply (ArithmeticBoundedBlockMapping.map_block 2 (width F));[|exact A].
 match goal with |-derives (?A0::?ctx) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 2 (width F) G A0);pose proof (here ctx A0) as v end.
 apply and_intro;[exact v|]. pose proof (and_left _ _ _ v) as ans;pose proof (and_left _ _ _ ans) as pt.
 assert (flat:derives _ (ArithmeticFusedFlatPair.flat (up_parameters 2 (terminal F))(mvf (fun i=>2+i) f)(Var 1)(Var 0))) by (apply and_intro;get pt).
 pose proof (mv _ M) as mm;rewrite base_ren in mm. pose proof (mv _ R) as rr;rewrite ArithmeticFusedSpineContinue.replay_ren in rr.
 eapply (all _ (up_parameters 2 O)(up_parameters 2 K)(up_parameters 2 (terminal F))(up_parameters 2 (destination F))(visible (up_parameters 2 O)(up 2 m))).
 - exact rr.
 - exact (history _ _ _ _ _ _ _ _ mm flat).
 - do 2 eapply and_right;exact v.
Qed.
End ArithmeticFusedFlatHistory.
Print Assumptions ArithmeticFusedFlatHistory.attach.
