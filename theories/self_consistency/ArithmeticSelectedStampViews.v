(** Inverting the selected-index certificate fixes the variable grade and
    retrieves the actual correlated child stamps under either binder. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticTreeCodes ArithmeticTreeDeductions
 ArithmeticParallelHistorySortAgreement ArithmeticFactTransport ArithmeticNaturalFunctionality ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax
 ArithmeticArgumentPruning ArithmeticPairDeductions ArithmeticBinaryConstructors ArithmeticRankedRedexProgram
 ArithmeticSelectedStampProgram ArithmeticSelectedStampCases ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticSelectedStampViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampProgram.ArithmeticSelectedStampProgram
 ArithmeticSelectedStampCases.ArithmeticSelectedStampCases.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation app:=ArithmeticRankedRedexProgram.app_stamp.
Definition parameters V Z R W (i:nat):=match i with 0=>V|1=>Z|2=>R|_=>Succ W end.
Ltac different E:=solve [apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact E];discriminate].
Theorem variable_across G V Z W R U T n k c l a (B:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (C:derives G (ArithmeticCheckerFacts.model U T (Succ U))) (M:derives G (model V R (Succ W) Z)) (O:derives G (selected Z V n k (unary TVar c) l a))
 (N:derives G (ArithmeticCheckerFacts.fact T (Succ U) Natural [c;k])):derives G (Eq l a).
Proof.
 eapply (invert G (parameters V Z R W));[exact M|exact O|].
 intros J f move q s en ek et el ea test data;rewrite ArithmeticArgumentPruning.unary_rename in et.
 destruct q as [|o|[]|];try different et.
 destruct o;[eapply transitivity;[apply symmetry;exact el|exact ea]| |].
 all: pose proof (move _ N) as nn;rewrite ArithmeticCheckerFacts.fact_rename in nn;cbn [map rename_term] in nn;
 pose proof (move _ B) as mm;rewrite ArithmeticCheckerFacts.model_rename in mm;
 pose proof (move _ C) as cc;rewrite ArithmeticCheckerFacts.model_rename in cc;
 assert (e:derives J (Eq (s 4) (s 1))) by (eapply transitivity;[|apply symmetry;exact ek];
 eapply ArithmeticParallelHistorySortAgreement.number;[exact mm|exact cc|eapply ArithmeticTreeDeductions.unary_injective;exact et|exact data|exact nn]).
 all: apply false_elim;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
 - eapply right_equality;[apply symmetry;exact e|eapply and_left;exact test].
 - eapply right_equality;[exact e|eapply and_left;exact test].
Qed.
Theorem variable G V Z W R n k c l a (B:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (M:derives G (model V R (Succ W) Z)) (O:derives G (selected Z V n k (unary TVar c) l a))
 (N:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [c;k])):derives G (Eq l a).
Proof. eapply variable_across;[exact B|exact B|exact M|exact O|exact N]. Qed.
Definition btag (lam:bool):=if lam then TLam else TPi.
Theorem binder G V Z W R n k x y l r g b a lam (M:derives G (model V R (Succ W) Z))
 (O:derives G (selected Z V n k (binary (btag lam) x y) (bind g b l r) a)):
 derives G (And (selected Z V n k x l a) (selected Z V (Succ n) (Succ k) y r a)).
Proof.
 eapply (invert G (parameters V Z R W));[exact M|exact O|].
 intros J f move q s en ek et el ea test data;rewrite ArithmeticBinaryConstructors.binary_rename in et.
 unfold bind in el;rewrite !ArithmeticCallSyntax.pair_rename in el.
 destruct lam,q as [|[]|[]|];try different et.
 all: destruct data as [L H];cbn [rename_formula];rewrite !selected_rename;apply and_intro;
 [eapply ArithmeticFactTransport.transport;[|exact L]|eapply ArithmeticFactTransport.transport;[|exact H]];
 repeat split;first [exact en|exact ek|apply successor;exact en|apply successor;exact ek|eapply ArithmeticBinaryConstructors.binary_first;exact et|
 eapply ArithmeticBinaryConstructors.binary_second;exact et|eapply ArithmeticPairDeductions.first;eapply ArithmeticPairDeductions.second;exact el|
 eapply ArithmeticPairDeductions.second;eapply ArithmeticPairDeductions.second;exact el|exact ea|exact tt].
Qed.
Theorem application G V Z W R n k x y l r g a (M:derives G (model V R (Succ W) Z))
 (O:derives G (selected Z V n k (binary TApp x y) (app g l r) a)):
 derives G (And (selected Z V n k x l a) (selected Z V n k y r a)).
Proof.
 eapply (invert G (parameters V Z R W));[exact M|exact O|].
 intros J f move q s en ek et el ea test data;rewrite ArithmeticBinaryConstructors.binary_rename in et.
 unfold app in el;rewrite !ArithmeticCallSyntax.pair_rename in el.
 destruct q as [|[]|[]|];try different et.
 destruct data as [L H];cbn [rename_formula];rewrite !selected_rename;apply and_intro;
 [eapply ArithmeticFactTransport.transport;[|exact L]|eapply ArithmeticFactTransport.transport;[|exact H]];
 repeat split;first [exact en|exact ek|eapply ArithmeticBinaryConstructors.binary_first;exact et|eapply ArithmeticBinaryConstructors.binary_second;exact et|
 eapply ArithmeticPairDeductions.first;eapply ArithmeticPairDeductions.second;exact el|
 eapply ArithmeticPairDeductions.second;eapply ArithmeticPairDeductions.second;exact el|exact ea|exact tt].
Qed.
End ArithmeticSelectedStampViews.
Print Assumptions ArithmeticSelectedStampViews.variable_across.
Print Assumptions ArithmeticSelectedStampViews.variable.
Print Assumptions ArithmeticSelectedStampViews.binder.
Print Assumptions ArithmeticSelectedStampViews.application.
