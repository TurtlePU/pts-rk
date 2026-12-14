(** A guarded binder exposes the exact domain grade at every selected occurrence of the variable it binds. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticTreeCodes ArithmeticTreeDeductions
 ArithmeticParallelHistorySortAgreement ArithmeticFactTransport ArithmeticNaturalFunctionality ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax
 ArithmeticArgumentPruning ArithmeticPairDeductions ArithmeticBinaryConstructors ArithmeticRankedRedexProgram
 ArithmeticSelectedStampProgram ArithmeticGuardedStampProgram ArithmeticGuardedStampCases ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticGuardedStampViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticGuardedStampProgram.ArithmeticGuardedStampProgram
 ArithmeticGuardedStampCases.ArithmeticGuardedStampCases.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation app:=ArithmeticRankedRedexProgram.app_stamp.
Ltac different E:=solve [apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact E];discriminate].

Definition btag (lam:bool):=if lam then TLam else TPi.
Theorem binder G V T Z n x y l r g b lam (M:derives G (model V T (Succ V) Z))
 (O:derives G (guarded Z V n (binary (btag lam) x y) (bind g b l r))):
 derives G (And (guarded Z V n x l) (And (guarded Z V (Succ n) y r) (ArithmeticSelectedStampProgram.selected T V (Succ n) Zero y r b))).
Proof.
 eapply (invert G V T Z);[exact M|exact O|].
 intros J f move q s en et el data bd;rewrite ArithmeticBinaryConstructors.binary_rename in et.
 unfold bind in el;rewrite !ArithmeticCallSyntax.pair_rename in el;destruct lam,q as [[]|[]|];try different et.
 all: destruct data as [L H];cbn [rename_formula];rewrite !guarded_rename,ArithmeticSelectedStampProgram.selected_rename;
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact L]|apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact H]|eapply ArithmeticFactTransport.transport;[|exact bd]]];
 repeat split;first [exact en|apply successor;exact en|eapply ArithmeticBinaryConstructors.binary_first;exact et|
 eapply ArithmeticBinaryConstructors.binary_second;exact et|eapply ArithmeticPairDeductions.first;eapply ArithmeticPairDeductions.second;exact el|
 eapply ArithmeticPairDeductions.second;eapply ArithmeticPairDeductions.second;exact el|eapply ArithmeticPairDeductions.second;eapply ArithmeticPairDeductions.first;exact el|apply eq_reflexivity|exact tt].
Qed.
Theorem application G V T Z n x y l r g (M:derives G (model V T (Succ V) Z))
 (O:derives G (guarded Z V n (binary TApp x y) (app g l r))):
 derives G (And (guarded Z V n x l) (guarded Z V n y r)).
Proof.
 eapply (invert G V T Z);[exact M|exact O|].
 intros J f move q s en et el data bd;rewrite ArithmeticBinaryConstructors.binary_rename in et.
 unfold app in el;rewrite !ArithmeticCallSyntax.pair_rename in el;destruct q as [[]|[]|];try different et.
 destruct data as [L H];cbn [rename_formula];rewrite !guarded_rename;apply and_intro;
 [eapply ArithmeticFactTransport.transport;[|exact L]|eapply ArithmeticFactTransport.transport;[|exact H]];
 repeat split;first [exact en|eapply ArithmeticBinaryConstructors.binary_first;exact et|
 eapply ArithmeticBinaryConstructors.binary_second;exact et|eapply ArithmeticPairDeductions.first;eapply ArithmeticPairDeductions.second;exact el|
 eapply ArithmeticPairDeductions.second;eapply ArithmeticPairDeductions.second;exact el|exact tt].
Qed.
End ArithmeticGuardedStampViews.
Print Assumptions ArithmeticGuardedStampViews.binder.
Print Assumptions ArithmeticGuardedStampViews.application.
