(** Rebase each captured atomic row at its actual current target context.
    Original, variable and computed support share the existing constructive
    prefix rebase. No typing in an older source table is required. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetReamount ArithmeticTypingOffsetOrigin ArithmeticFusedFutureTyping ArithmeticFusedFutureEntry
 ArithmeticFusedFutureStored ArithmeticFusedFutureSupportedValue ArithmeticPrefixTypingSupport.
Module ArithmeticFusedClosureSupportRebase.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Definition depth_equal G P L n l X u V (EQ:derives G (Eq n l))
 (H:derives G (ArithmeticPrefixTypingSupport.support P L n X Zero n X u V)):
 derives G (ArithmeticPrefixTypingSupport.support P L l X Zero l X u V).
Proof.
 pose proof (eq_subst G n l (ArithmeticPrefixTypingSupport.support
 (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P) (shift_term L)
 (Var 0) (shift_term X) Zero (Var 0) (shift_term X) (shift_term u) (shift_term V))) as E.
 unfold inst in E;rewrite !ArithmeticPrefixTypingSupport.support_subst,
 !ArithmeticTypingOffsetParameters.parameters_inst in E.
 cbn [subst_term replace_zero] in E;rewrite !instantiate_shift_term in E;exact (E EQ H).
Defined.
Definition row G P J L n D d X l h c s u V I
 (OB:normal_bound J=ArithmeticTypingOffsetParameters.out_aux_bound P)
 (OT:normal_table J=ArithmeticTypingOffsetParameters.out_aux P)
 (H:derives G (ArithmeticFusedFutureSupportedValue.start P J n D d X h c s u V))
 (EQ:derives G (Eq l (Add n d)))
 (OLD:derives G (ArithmeticPrefixTypingSupport.support P L n D d l X u V))
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticTypingOffsetReamount.at_amount P h I)))
 (BU:derives G (Le u (ArithmeticTypingOffsetParameters.src_bound P)))
 (BV:derives G (Le V (ArithmeticTypingOffsetParameters.src_bound P))):
 derives G (ArithmeticPrefixTypingSupport.support (ArithmeticTypingOffsetReamount.at_amount P h I) L
 (Add n d) X Zero (Add n d) X u V).
Proof.
 pose proof (ArithmeticFusedFutureSupportedValue.all G P J n D d X l h c s u V I L H EQ OLD) as LOC.
 pose proof (and_right _ _ _ (and_right _ _ _ LOC)) as FUT.
 eapply ArithmeticPrefixTypingSupport.computed;[exact MQ|exact BU|exact BV|exact (and_left _ _ _ LOC)|
 exact (and_left _ _ _ (and_right _ _ _ LOC))|].
 unfold ArithmeticFusedFutureTyping.all_prefixes,ArithmeticFusedFutureTyping.point,ArithmeticTypedEnvironmentSyntax.typing in FUT|-*.
 cbn [normal_bound normal_table up_parameters rename_parameters map_parameters ArithmeticFusedFutureEntry.readout] in FUT|-*.
 rewrite OB,OT in FUT;exact FUT.
Defined.
Definition row_at G P J L n D d X l h c s u V I
 (OB:normal_bound J=ArithmeticTypingOffsetParameters.out_aux_bound P)
 (OT:normal_table J=ArithmeticTypingOffsetParameters.out_aux P)
 (H:derives G (ArithmeticFusedFutureSupportedValue.start P J n D d X h c s u V))
 (EQ:derives G (Eq l (Add n d)))
 (OLD:derives G (ArithmeticPrefixTypingSupport.support P L n D d l X u V))
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticTypingOffsetReamount.at_amount P h I)))
 (BU:derives G (Le u (ArithmeticTypingOffsetParameters.src_bound P)))
 (BV:derives G (Le V (ArithmeticTypingOffsetParameters.src_bound P))):
 derives G (ArithmeticPrefixTypingSupport.support (ArithmeticTypingOffsetReamount.at_amount P h I) L l X Zero l X u V).
Proof. exact (depth_equal G (ArithmeticTypingOffsetReamount.at_amount P h I) L (Add n d) l X u V
 (symmetry G _ _ EQ) (row G P J L n D d X l h c s u V I OB OT H EQ OLD MQ BU BV)). Defined.
End ArithmeticFusedClosureSupportRebase.
Print Assumptions ArithmeticFusedClosureSupportRebase.row.
Print Assumptions ArithmeticFusedClosureSupportRebase.row_at.
