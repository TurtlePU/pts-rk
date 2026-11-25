(** Read both selected names against the actual source substitutions. The
    four resulting judgements use the output names from those readbacks. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedSingleSetup ArithmeticTypedSingleFrame
 ArithmeticSourceTypedEndpoint ArithmeticTypedSourceTransfer ArithmeticNeutralClassifierReadback ArithmeticIdentityReplaceSyntax
 ArithmeticFusedFutureFrameEntries ArithmeticFusedOuterRootOutput ArithmeticFusedOuterEndpointPacket ArithmeticFusedOuterComparison
 ArithmeticFusedOuterReadback ArithmeticWorkerConstructionSetup ArithmeticFusedEnvironmentWidth ArithmeticFusedZeroFrameWitnesses
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticTypedModelSyntax ArithmeticBinaryConstructors.
Module ArithmeticFusedOuterCapturedEndpoint.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=(binary GExtend).
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation src:=ArithmeticTypedSingleSetup.source.
Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation point:=ArithmeticFusedOuterEndpointPacket.point.
Local Abbreviation input:=ArithmeticFusedOuterRootOutput.input.
Local Abbreviation output:=ArithmeticFusedOuterRootOutput.output.
Local Abbreviation selected:=ArithmeticFusedOuterRootOutput.selected.
Local Abbreviation rhs P n U t u x h:=(ArithmeticNeutralClassifierReadback.pair (syntax_bound P) (syntax_table P) (normal_bound P) (normal_table P) n U t u x h).
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let r:=constr:(and_right _ _ _ H) in field r].
Definition open_output G s n D E t B c X (r:derives G (output s n D E t B c))
 (use:forall J f,mv G J f->forall v V,derives J (point (K (move_setup f s)) (interpretation (move_setup f s))
 (rn f n) (rn f D) (rn f E) (rn f t) (rn f B) (rn f c) v V)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact r]. unfold ArithmeticQuantifierBlocks.raise.
 pose (f:=fun i:nat=>2+i). match goal with |-derives (?F::?J) _=>pose (move:=ArithmeticFusedZeroFrameWitnesses.raised 2 (ArithmeticFusedEnvironmentWidth.limit (bound s)) G F) end.
 eapply (use _ f move (Var 1) (Var 0));rewrite <-interp_ren;apply here.
Defined.
Definition at_names G H s M n D A U a av I t B c u z x h y j v V
 (inp:derives G (input H n D A U a av I t B c)) (paid:derives G (selected s))
 (hi:derives G (inc (interpretation s) M))
 (subject:derives G (rhs (src H) n U t u x h)) (classifier:derives G (rhs (src H) n U B z y j))
 (r:derives G (point (K s) (interpretation s) n D (ext I U) t B c v V)):derives G (typed M n D u z c).
Proof.
 unfold input in inp;pose (frame:=and_left _ _ _ (and_right _ _ _ inp)).
 pose (compact:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ paid)))))).
 eapply ArithmeticFusedOuterReadback.typed;[exact hi| | |exact (and_right _ _ _ (and_right _ _ _ r))].
 - eapply (ArithmeticFusedOuterComparison.identify G H (K s) n I U t u x h v).
   unfold ArithmeticFusedOuterComparison.demand;repeat first [exact compact|exact subject|field inp|field frame|field r|apply and_intro].
 - eapply (ArithmeticFusedOuterComparison.identify G H (K s) n I U B z y j V).
   unfold ArithmeticFusedOuterComparison.demand;repeat first [exact compact|exact classifier|field inp|field frame|field r|apply and_intro].
Defined.
Definition conclude G H s M n D A U a av I t B c u z x h y j
 (inp:derives G (input H n D A U a av I t B c)) (paid:derives G (selected s))
 (hi:derives G (inc (interpretation s) M))
 (subject:derives G (rhs (src H) n U t u x h)) (classifier:derives G (rhs (src H) n U B z y j))
 (r:derives G (output s n D (ext I U) t B c)):derives G (typed M n D u z c).
Proof.
 eapply open_output;[exact r|];intros J f move v V pt.
 rewrite ArithmeticBinaryConstructors.binary_rename in pt.
 pose proof (move _ inp) as ii;rewrite ArithmeticFusedOuterRootOutput.input_ren in ii.
 pose proof (move _ paid) as pp;rewrite ArithmeticFusedOuterRootOutput.selected_ren in pp.
 pose proof (move _ hi) as mm;rewrite ArithmeticTypedSourceTransfer.includes_rename,interp_ren in mm.
 pose proof (move _ subject) as xx;rewrite ArithmeticNeutralClassifierReadback.pair_ren in xx.
 pose proof (move _ classifier) as yy;rewrite ArithmeticNeutralClassifierReadback.pair_ren in yy.
 rewrite ArithmeticSourceTypedEndpoint.typed_ren;eapply at_names;[exact ii|exact pp|exact mm|exact xx|exact yy|exact pt].
Defined.
End ArithmeticFusedOuterCapturedEndpoint.
Print Assumptions ArithmeticFusedOuterCapturedEndpoint.conclude.
