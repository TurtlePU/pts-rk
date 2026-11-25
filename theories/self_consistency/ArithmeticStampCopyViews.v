(** Invert the literal copy. At a selected variable the output is the whole
    argument stamp. Retained binders keep both interface grades and expose
    the independently substituted stamps of both children. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticTreeCodes ArithmeticTreeDeductions
 ArithmeticParallelHistorySortAgreement ArithmeticFactTransport ArithmeticNaturalFunctionality ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallCongruence
 ArithmeticArgumentPruning ArithmeticPairDeductions ArithmeticBinaryConstructors ArithmeticRankedRedexProgram
 ArithmeticStampCopyProgram ArithmeticStampCopyCases ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticStampCopyViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticStampCopyProgram.ArithmeticStampCopyProgram
 ArithmeticStampCopyCases.ArithmeticStampCopyCases.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation app:=ArithmeticRankedRedexProgram.app_stamp.
Definition parameters V Z R W (i:nat):=match i with 0=>V|1=>Z|2=>R|_=>Succ W end.
Ltac different E:=solve [apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact E];discriminate].
Theorem sort G V Z W R arg k c l a (M:derives G (model V R (Succ W) Z)) (O:derives G (copied Z V arg k (unary TSort c) l a)):derives G (Eq Zero a).
Proof. eapply (invert G (parameters V Z R W));[exact M|exact O|];intros J f mv q s en ek et el ea test data;rewrite ArithmeticArgumentPruning.unary_rename in et;destruct q as [|[]|[]|];first [exact ea|different et]. Qed.
Theorem selected_variable G V Z W R U T arg k c l a (B:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (C:derives G (ArithmeticCheckerFacts.model U T (Succ U))) (M:derives G (model V R (Succ W) Z)) (O:derives G (copied Z V arg k (unary TVar c) l a))
 (N:derives G (ArithmeticCheckerFacts.fact T (Succ U) Natural [c;k])):derives G (Eq arg a).
Proof.
 eapply (invert G (parameters V Z R W));[exact M|exact O|].
 intros J f move q s en ek et el ea test data;rewrite ArithmeticArgumentPruning.unary_rename in et.
 destruct q as [|o|[]|];try different et.
 destruct o;[eapply transitivity;[apply symmetry;exact en|exact ea]| |].
 all: pose proof (move _ N) as nn;rewrite ArithmeticCheckerFacts.fact_rename in nn;cbn [map rename_term] in nn;
 pose proof (move _ B) as mm;rewrite ArithmeticCheckerFacts.model_rename in mm;
 pose proof (move _ C) as cc;rewrite ArithmeticCheckerFacts.model_rename in cc;
 assert (e:derives J (Eq (s 4) (s 1))) by (eapply transitivity;[|apply symmetry;exact ek];
 eapply ArithmeticParallelHistorySortAgreement.number;[exact mm|exact cc|eapply ArithmeticTreeDeductions.unary_injective;exact et|exact data|exact nn]).
 all: apply false_elim;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
 - eapply right_equality;[apply symmetry;exact e|eapply and_left;exact test].
 - eapply right_equality;[exact e|eapply and_left;exact test].
Qed.

Theorem retained_variable G V Z W R U T arg k c l a i (B:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (C:derives G (ArithmeticCheckerFacts.model U T (Succ U))) (M:derives G (model V R (Succ W) Z)) (O:derives G (copied Z V arg k (unary TVar c) l a))
 (N:derives G (ArithmeticCheckerFacts.fact T (Succ U) Natural [c;i])) (D:derives G (Not (Eq i k))):derives G (Eq l a).
Proof.
 eapply (invert G (parameters V Z R W));[exact M|exact O|].
 intros J f mv q s en ek et el ea test data;rewrite ArithmeticArgumentPruning.unary_rename in et;destruct q as [|o|[]|];try different et.
 destruct o;try (eapply transitivity;[apply symmetry;exact el|exact ea]).
 pose proof (mv _ N) as nn;rewrite ArithmeticCheckerFacts.fact_rename in nn;cbn [map rename_term] in nn;pose proof (mv _ B) as mb;rewrite ArithmeticCheckerFacts.model_rename in mb;pose proof (mv _ C) as mc;rewrite ArithmeticCheckerFacts.model_rename in mc.
 apply false_elim;eapply imp_elim;[exact (mv _ D)|];eapply transitivity;[apply symmetry;eapply ArithmeticParallelHistorySortAgreement.number;[exact mb|exact mc|eapply ArithmeticTreeDeductions.unary_injective;exact et|exact data|exact nn]|exact ek].
Qed.
Definition btag (lam:bool):=if lam then TLam else TPi.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rn:=rename_term.
Local Abbreviation trans:=ArithmeticFactTransport.transport.
Theorem binder G V Z W R arg k a b l r g d bit out X (M:derives G (model V R (Succ W) Z))
 (O:derives G (copied Z V arg k (binary (btag bit) a b) (bind g d l r) out))
 (use:forall K f lc rc,ext G K f->derives K (Eq (rn f out) (bind (rn f g) (rn f d) lc rc))->
 derives K (copied (rn f Z) (rn f V) (rn f arg) (rn f k) (rn f a) (rn f l) lc)->
 derives K (copied (rn f Z) (rn f V) (rn f arg) (Succ (rn f k)) (rn f b) (rn f r) rc)->derives K (rename_formula f X)):derives G X.
Proof.
 eapply (invert G (parameters V Z R W));[exact M|exact O|].
 intros J f v q s en ek et el eo test data;rewrite ArithmeticBinaryConstructors.binary_rename in et;unfold bind in el;rewrite !ArithmeticCallSyntax.pair_rename in el.
 destruct bit,q as [|[]|[]|];try different et.
 all: destruct data as [L H];eapply (use J f (s 9) (s 10) v);[eapply transitivity;[apply symmetry;exact eo|]|eapply trans;[|exact L]|eapply trans;[|exact H]].
 all: try solve [repeat split;first [exact en|exact ek|apply successor;exact ek|eapply ArithmeticBinaryConstructors.binary_first;exact et|eapply ArithmeticBinaryConstructors.binary_second;exact et|eapply ArithmeticPairDeductions.first;eapply ArithmeticPairDeductions.second;exact el|eapply ArithmeticPairDeductions.second;eapply ArithmeticPairDeductions.second;exact el|apply eq_reflexivity|exact tt]].
 all: apply ArithmeticCallCongruence.pair_equal;[|apply eq_reflexivity];eapply ArithmeticPairDeductions.first;exact el.
Qed.
Theorem application G V Z W R arg k a b l r g out X (M:derives G (model V R (Succ W) Z))
 (O:derives G (copied Z V arg k (binary TApp a b) (app g l r) out))
 (use:forall K f lc rc,ext G K f->derives K (Eq (rn f out) (app (rn f g) lc rc))->
 derives K (copied (rn f Z) (rn f V) (rn f arg) (rn f k) (rn f a) (rn f l) lc)->
 derives K (copied (rn f Z) (rn f V) (rn f arg) (rn f k) (rn f b) (rn f r) rc)->derives K (rename_formula f X)):derives G X.
Proof.
 eapply (invert G (parameters V Z R W));[exact M|exact O|].
 intros J f v q s en ek et el eo test data;rewrite ArithmeticBinaryConstructors.binary_rename in et;unfold app in el;rewrite !ArithmeticCallSyntax.pair_rename in el.
 destruct q as [|[]|[]|];try different et.
 all: destruct data as [L H];eapply (use J f (s 9) (s 10) v);[eapply transitivity;[apply symmetry;exact eo|]|eapply trans;[|exact L]|eapply trans;[|exact H]].
 all: try solve [repeat split;first [exact en|exact ek|apply successor;exact ek|eapply ArithmeticBinaryConstructors.binary_first;exact et|eapply ArithmeticBinaryConstructors.binary_second;exact et|eapply ArithmeticPairDeductions.first;eapply ArithmeticPairDeductions.second;exact el|eapply ArithmeticPairDeductions.second;eapply ArithmeticPairDeductions.second;exact el|apply eq_reflexivity|exact tt]].
 all: apply ArithmeticCallCongruence.pair_equal;[|apply eq_reflexivity];eapply ArithmeticPairDeductions.first;exact el.
Qed.
End ArithmeticStampCopyViews.
Print Assumptions ArithmeticStampCopyViews.selected_variable.
Print Assumptions ArithmeticStampCopyViews.binder.
Print Assumptions ArithmeticStampCopyViews.application.
