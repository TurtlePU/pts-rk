(** Compare the roots supplied by two literal stamp-copy tables. The
    variable case uses the same decoded numeral in both raw observers. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticTreeDeductions ArithmeticCallCongruence
 ArithmeticSourceModelWitnesses ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticRankedSubstitutionNodeData ArithmeticRankStampShiftFrame ArithmeticStampCopyAgreementSyntax ArithmeticStampCopyProgram ArithmeticStampCopyCases
 ArithmeticStampCopyViews ArithmeticStampCopyChildWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticStampCopyAgreementRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticStampCopyAgreementSyntax.ArithmeticStampCopyAgreementSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation source:=ArithmeticRankedRedexCases.source.
Local Abbreviation stamp:=ArithmeticRankedRedexCases.stamp.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation rebuilt:=ArithmeticRankedSubstitutionNodeData.rebuilt.
Local Abbreviation leaf:=ArithmeticRankedRedexProgram.Leaf.
Local Abbreviation var:=(unary TVar).
Definition observers (p:fs):=And (ArithmeticStampCopyProgram.model (p 4)(p 7)(Succ(p 6))(p 5))
 (And (ArithmeticStampCopyProgram.model (p 8)(p 11)(Succ(p 10))(p 9))
 (And (ArithmeticCheckerFacts.model (p 6)(p 7)(Succ(p 6)))(ArithmeticCheckerFacts.model (p 10)(p 11)(Succ(p 10))))).
Lemma observers_ren p f:rename_formula f (observers p)=observers (ren f p).
Proof. unfold observers;cbn [rename_formula];rewrite !ArithmeticStampCopyProgram.model_rename,!ArithmeticCheckerFacts.model_rename;reflexivity. Qed.
Lemma cp_ren p flag k t l a f:rename_formula f (cp p flag k t l a)=cp (ren f p) flag (rn f k)(rn f t)(rn f l)(rn f a).
Proof. destruct flag;unfold cp;rewrite ArithmeticStampCopyProgram.copied_rename;reflexivity. Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let v:=constr:(and_right _ _ _ H) in get v].
Definition variable G p k c l a b (M:derives G (observers p))(A:derives G (cp p false k (var c) l a))(B:derives G (cp p true k (var c) l b)):derives G (Eq a b).
Proof.
 eapply (ArithmeticStampCopyCases.invert G (ArithmeticStampCopyViews.parameters (p 4)(p 5)(p 7)(p 6)) (p 12) k (var c) l a);[get M|exact A|].
 intros J f m q s en ek et el ea test data;rewrite ArithmeticArgumentPruning.unary_rename in et.
 destruct q as [|o|[]|];try solve [apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et];discriminate].
 pose proof (m _ M) as mm;rewrite observers_ren in mm;pose proof (m _ B) as bb;rewrite cp_ren,ArithmeticArgumentPruning.unary_rename in bb.
 pose (Q:=ren f p).
 assert (right:derives J (ArithmeticStampCopyProgram.copied (Q 9)(Q 8)(s 0)(s 1)(var (s 3))(s 7)(rn f b))).
 { eapply ArithmeticFactTransport.transport;[|exact bb];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;assumption]. }
 cbn [rename_formula];eapply transitivity;[apply symmetry;exact ea|].
 destruct o.
 - eapply (ArithmeticStampCopyViews.selected_variable J (Q 8)(Q 9)(Q 10)(Q 11)(Q 6)(Q 7));[get mm|get mm|get mm|exact right|exact data].
 - eapply (ArithmeticStampCopyViews.retained_variable J (Q 8)(Q 9)(Q 10)(Q 11)(Q 6)(Q 7));[get mm|get mm|get mm|exact right|exact data|].
   apply imp_intro;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|eapply right_equality;[apply symmetry;apply here|apply under;eapply and_left;exact test]].
 - eapply (ArithmeticStampCopyViews.retained_variable J (Q 8)(Q 9)(Q 10)(Q 11)(Q 6)(Q 7));[get mm|get mm|get mm|exact right|exact data|].
   apply imp_intro;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|eapply right_equality;[apply here|apply under;eapply and_left;exact test]].
Qed.
Definition leaves G p bit s k a b (M:derives G (observers p))(A:derives G (cp p false k (source (leaf bit) s)(stamp (leaf bit) s) a))
 (B:derives G (cp p true k (source (leaf bit) s)(stamp (leaf bit) s) b)):derives G (Eq a b).
Proof. destruct bit;[eapply variable;[exact M|exact A|exact B]|].
 eapply transitivity;[apply symmetry;eapply (ArithmeticStampCopyViews.sort G (p 4)(p 5)(p 6)(p 7));[get M|exact A]|eapply (ArithmeticStampCopyViews.sort G (p 8)(p 9)(p 10)(p 11));[get M|exact B]].
Qed.
Definition child_cut (binder:bool) k:=if binder then Succ k else k.
Definition parts G p side binder bit s k a X (M:derives G (observers p))(A:derives G (cp p side k (source (shape binder bit) s)(stamp (shape binder bit) s) a))
 (go:forall J f l r,ext G J f->derives J (Eq (rn f a)(rebuilt binder bit (ren f s) l r))->
 derives J (cp (ren f p) side (rn f k)(rn f(s 2))(rn f(s 4)) l)->
 derives J (cp (ren f p) side (child_cut binder (rn f k))(rn f(s 3))(rn f(s 5)) r)->derives J (rename_formula f X)):derives G X.
Proof.
 destruct side,binder.
 - eapply (ArithmeticStampCopyViews.binder G (p 8)(p 9)(p 10)(p 11)(p 12) k (s 2)(s 3)(s 4)(s 5)(ArithmeticRankedRedexCases.grade (ArithmeticRankedRedexProgram.Binder bit) s)(s 10) bit a);[get M|destruct bit;exact A|destruct bit;exact go].
 - eapply (ArithmeticStampCopyViews.application G (p 8)(p 9)(p 10)(p 11)(p 12) k (s 2)(s 3)(s 4)(s 5)(s 10) a);[get M|destruct bit;exact A|destruct bit;exact go].
 - eapply (ArithmeticStampCopyViews.binder G (p 4)(p 5)(p 6)(p 7)(p 12) k (s 2)(s 3)(s 4)(s 5)(ArithmeticRankedRedexCases.grade (ArithmeticRankedRedexProgram.Binder bit) s)(s 10) bit a);[get M|destruct bit;exact A|destruct bit;exact go].
 - eapply (ArithmeticStampCopyViews.application G (p 4)(p 5)(p 6)(p 7)(p 12) k (s 2)(s 3)(s 4)(s 5)(s 10) a);[get M|destruct bit;exact A|destruct bit;exact go].
Qed.
End ArithmeticStampCopyAgreementRows.
Print Assumptions ArithmeticStampCopyAgreementRows.variable.
