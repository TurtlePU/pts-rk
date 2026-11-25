(** Select both elementary models for a captured frame before observing its return. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticDomainSyntax
 ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetSetup ArithmeticSupportedLiftNumerics ArithmeticSupportedLiftActions
 ArithmeticTypedModelSyntax ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroModelChoice
 ArithmeticFusedZeroSelection ArithmeticFusedZeroSelectionActions ArithmeticFusedReentryCarrier ArithmeticFusedCapturedNumerics
 ArithmeticFusedCapturedPrefix ArithmeticFusedFutureFrameEntries.
Module ArithmeticFusedIndexedNestedSelection.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module N:=ArithmeticFusedCapturedNumerics.ArithmeticFusedCapturedNumerics.
Module P:=ArithmeticFusedCapturedPrefix.ArithmeticFusedCapturedPrefix.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation rn:=rename_term.
Local Abbreviation lim s:=(ArithmeticFusedReentryCarrier.terminal (N.carrier s)).
Definition choose G O s v X (step:forall H f,mv G H f->forall R N0 sel Rt Nt Wt It,
 derives H (ArithmeticTypingOffsetSetup.conditions (P.source (rename_parameters f O) (move_setup f s)(move_frame f v) R N0 sel))->
 derives H (ArithmeticTypedModelSyntax.point (lim (move_setup f s)) Rt Nt Wt It)->derives H (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticFusedZeroModelChoice.offset G (ArithmeticFusedZeroSelection.old O) (normal_bound O) (N.helpers O s v) (N.data O s v)).
 intros H f move R N0 sel mp.
 eapply (ArithmeticFusedZeroModelChoice.typed H (rn f (lim s))).
 intros J i move' Rt Nt Wt It mt cost.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (step J (fun a=>i (f a)) (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ move move') (rn i R) (rn i N0)
  (fun j=>rn i (sel j)) Rt Nt Wt It).
 - pose proof (move' _ mp) as ms.
   rewrite ArithmeticTypingOffsetSetup.conditions_rename,ArithmeticSupportedLiftActions.selected_rename,!ArithmeticEquality.rename_term_comp in ms.
   rewrite ArithmeticFusedZeroSelectionActions.old_ren,N.helpers_ren,N.data_ren in ms;exact ms.
 - rewrite ArithmeticEquality.rename_term_comp,ArithmeticFusedReentryCarrier.terminal_ren,N.carrier_ren in mt;exact mt.
Defined.
End ArithmeticFusedIndexedNestedSelection.
Print Assumptions ArithmeticFusedIndexedNestedSelection.choose.
