(** Evaluate the original subject and its classifier on the same singleton
    root. Both names leave the insertion-table quantifier together. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticOffsetEnvironmentSetup ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedSingleSetup ArithmeticTypedSingleFrame ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetSetup
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureCompactChoice ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureBinderActions
 ArithmeticFusedFutureWindow ArithmeticFusedApplicationRange ArithmeticFusedFuturePhysicalRoot ArithmeticFusedOuterRootNames
 ArithmeticFusedOuterApplicationFamily ArithmeticFusedOuterSingle ArithmeticFusedOuterEndpointPacket ArithmeticFusedEnvironmentWidth
 ArithmeticFusedZeroFrameWitnesses ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseAssignments
 ArithmeticArgumentPruning ArithmeticBinaryConstructors.
Module ArithmeticFusedOuterRootOutput.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation sort:=(unary TSort).
Local Abbreviation one:=(Succ Zero).
Local Abbreviation src:=ArithmeticTypedSingleSetup.source.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation root:=ArithmeticFusedOuterRootNames.physical_root.
Local Abbreviation loc:=ArithmeticFusedOuterRootNames.frame0.
Local Abbreviation cap:=ArithmeticFusedApplicationRange.capacity.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let r:=constr:(and_right _ _ _ H) in field r].
Definition input H n D A u a av I t B c:=And (ArithmeticTypedSingleSetup.conditions H)
 (And (ArithmeticTypedSingleFrame.frame H one n D A u a av I)
 (And (nf (src H) (Succ n) t) (And (ty (src H) (Succ n) (ext D A) t B)
 (And (nf (src H) (Succ n) B) (ty (src H) (Succ n) (ext D A) B (sort c)))))).
Definition selected s:=And (ArithmeticTypingOffsetSetup.conditions (independent s)) (And (conditions (classifier s))
 (And (ArithmeticFusedFutureCompactChoice.funded (maps s) (worker s) (width s) (duration s))
 (ArithmeticFusedFutureBinderChoice.chosen (origin s) (worker s) (original_ctx s) (original_target s)
 (width s) (bound s) (price s) (duration s) (tables s)))).
Definition output s n D E t B c:=ArithmeticFusedOuterEndpointPacket.result (K s) (interpretation s) n D E t B c
 (ArithmeticFusedEnvironmentWidth.limit (bound s)).
Lemma input_ren H n D A u a av I t B c f:rename_formula f (input H n D A u a av I t B c)=
 input (ArithmeticTypedSingleSetup.rename_parameters f H) (rn f n) (rn f D) (rn f A) (rn f u) (rn f a) (rn f av) (rn f I)
 (rn f t) (rn f B) (rn f c).
Proof. unfold input;cbn [rename_formula];rewrite ArithmeticTypedSingleSetup.conditions_rename,ArithmeticTypedSingleFrame.frame_rename,
 !ArithmeticHereditaryNormalSyntax.normal_rename,!ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename,
 ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma selected_ren s f:rename_formula f (selected s)=selected (move_setup f s).
Proof. unfold selected;cbn [rename_formula];rewrite ArithmeticTypingOffsetSetup.conditions_rename,conditions_rename,
 ArithmeticFusedFutureCompactChoice.funded_ren,ArithmeticFusedFutureBinderActions.choice_ren,independent_ren,class_ren;reflexivity. Qed.
Lemma output_ren s n D E t B c f:rename_formula f (output s n D E t B c)=output (move_setup f s)
 (rn f n) (rn f D) (rn f E) (rn f t) (rn f B) (rn f c).
Proof. unfold output;rewrite ArithmeticFusedOuterEndpointPacket.result_ren,interp_ren,ArithmeticFusedEnvironmentWidth.limit_ren;reflexivity. Qed.
Definition open_window G s v e X (r:derives G (ArithmeticFusedFutureWindow.result s v e))
 (use:forall J f,ArithmeticFusedZeroFrameWitnesses.move G J f->forall I,derives J (Le I (cap (move_setup f s)))->
 derives J (ArithmeticFusedFutureWindow.point (move_setup f s) (move_frame f v) (rn f e) I)->derives J (rename_formula f X)):
 derives G X.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact r]. unfold ArithmeticQuantifierBlocks.raise.
 pose (f:=fun i:nat=>1+i). match goal with |-derives (?F::?J) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 1 (cap s) G F) end.
 eapply (use _ f mv (Var 0));[rewrite <-ArithmeticFusedApplicationRange.capacity_ren;apply under,ArithmeticClauseAssignments.variable_bound;lia|apply here].
Defined.
Section WithTables.
Variables (method:ArithmeticFusedOuterApplicationFamily.physical) (G:list formula) (H:ArithmeticTypedSingleSetup.parameters)
 (n D A u a av I e:term) (W:ArithmeticWorkerConstructionSetup.parameters) (maps0:ArithmeticOffsetEnvironmentSetup.parameters) (tables0:ArithmeticFusedFutureBinderChoice.tables) (R N:term) (q:nat->term) (U Z:term).
Let E:=ext I u. Let s:=root H n D A E e W maps0 tables0 R N q U Z. Let v:=loc H n A u E s.
Variables (t B c:term) (inp:derives G (input H n D A u a av I t B c)) (tbl:derives G (selected s)).
Definition at_table J (fit:derives G (Le J (cap s))) (window:derives G (ArithmeticFusedFutureWindow.point s v e J)):
 derives G (output s n D E t B c).
Proof.
 unfold input in inp;unfold selected in tbl.
 pose (fund:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ tbl))).
 pose (wm:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ fund))).
 eapply (ArithmeticFusedOuterEndpointPacket.collect G (ArithmeticTypedSingleSetup.target H) s
 (ArithmeticFusedFutureWindow.narrow v e J) Zero t B c);[exact wm| |].
 all:eapply (ArithmeticFusedOuterSingle.evaluate G H n D A u a av I e W maps0 tables0 R N U Z q);first [exact method|exact window|exact fit|field inp|field tbl].
Defined.
Definition request:derives G (ArithmeticFusedFutureWindow.result s v e).
Proof. unfold input in inp;unfold selected in tbl.
 eapply (ArithmeticFusedOuterSingle.requested G H n D A u a av I e W maps0 tables0 R N U Z q);first [field inp|field tbl].
Defined.
End WithTables.
Definition compute (method:ArithmeticFusedOuterApplicationFamily.physical) G H n D A u a av I e W maps0 tables0 R N q U Z t B c
 (inp:derives G (input H n D A u a av I t B c))
 (tbl:derives G (selected (root H n D A (ext I u) e W maps0 tables0 R N q U Z))):
 derives G (output (root H n D A (ext I u) e W maps0 tables0 R N q U Z) n D (ext I u) t B c).
Proof.
 eapply open_window;[exact (request G H n D A u a av I e W maps0 tables0 R N q U Z t B c inp tbl)|].
 intros J f mv L fit win. pose proof (mv _ inp) as i0;rewrite input_ren in i0.
 pose proof (mv _ tbl) as paid;rewrite selected_ren,ArithmeticFusedOuterRootNames.physical_root_ren,ArithmeticBinaryConstructors.binary_rename in paid.
 rewrite ArithmeticFusedOuterRootNames.frame0_ren,ArithmeticFusedOuterRootNames.physical_root_ren,ArithmeticBinaryConstructors.binary_rename in win.
 rewrite ArithmeticFusedOuterRootNames.physical_root_ren,ArithmeticBinaryConstructors.binary_rename in fit.
 rewrite output_ren,ArithmeticFusedOuterRootNames.physical_root_ren,ArithmeticBinaryConstructors.binary_rename.
 eapply (at_table method);[exact i0|exact paid|exact fit|exact win].
Defined.
End ArithmeticFusedOuterRootOutput.
Print Assumptions ArithmeticFusedOuterRootOutput.at_table.
