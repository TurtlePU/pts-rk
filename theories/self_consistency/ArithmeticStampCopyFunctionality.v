(** The copied decoration is unique across independently allocated graphs.
    Bounded induction follows the old term, with the same replacement stamp
    at every cutoff. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticCallCongruence ArithmeticBinaryConstructors ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankStampShiftFrame ArithmeticRankedSubstitutionNodeData ArithmeticStampCopyChildWitnesses
 ArithmeticStampCopyAgreementSyntax ArithmeticStampCopyAgreementRows ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticStampCopyFunctionality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticStampCopyAgreementSyntax.ArithmeticStampCopyAgreementSyntax
 ArithmeticStampCopyAgreementRows.ArithmeticStampCopyAgreementRows.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation rebuilt:=ArithmeticRankedSubstitutionNodeData.rebuilt.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition rebuild G binder bit s a b x y (L:derives G (Eq a x))(R:derives G (Eq b y)):
 derives G (Eq (rebuilt binder bit s a b)(rebuilt binder bit s x y)).
Proof. destruct binder,bit;apply ArithmeticCallCongruence.pair_equal;first [apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal;[exact L|exact R]]. Qed.
Definition other G p binder bit s k a b l r (M:derives G (observers p))
 (B:derives G (cp p true k (source (shape binder bit) s)(stamp (shape binder bit) s) b))
 (E:derives G (Eq a (rebuilt binder bit s l r)))
 (L:derives G (cp p false k (s 2)(s 4) l))(R:derives G (cp p false (child_cut binder k)(s 3)(s 5) r))
 (I:derives G (at_code p (s 2)(s 4)))(J:derives G (at_code p (s 3)(s 5))):derives G (Eq a b).
Proof.
 eapply (parts G p true binder bit s k b);[exact M|exact B|].
 intros K f u v m dest left right.
 pose proof (m _ I) as ii;rewrite at_ren in ii;pose proof (m _ J) as jj;rewrite at_ren in jj.
 pose proof (m _ L) as ll;rewrite cp_ren in ll;pose proof (m _ R) as rr;rewrite cp_ren in rr.
 pose proof (m _ E) as ee;cbn [rename_formula] in ee|-*;rewrite ArithmeticStampCopyChildWitnesses.rebuilt_rename in ee.
 eapply transitivity;[exact ee|];eapply transitivity;[|apply symmetry;exact dest];apply rebuild.
 - exact (use _ _ _ _ _ _ _ ii ll left).
 - destruct binder;exact (use _ _ _ _ _ _ _ jj rr right).
Qed.
Definition nodes G p binder bit s k a b (M:derives G (observers p))
 (A:derives G (cp p false k (source (shape binder bit) s)(stamp (shape binder bit) s) a))
 (B:derives G (cp p true k (source (shape binder bit) s)(stamp (shape binder bit) s) b))
 (I:derives G (at_code p (s 2)(s 4)))(J:derives G (at_code p (s 3)(s 5))):derives G (Eq a b).
Proof.
 eapply (parts G p false binder bit s k a);[exact M|exact A|].
 intros K f l r m e left right;pose proof (m _ M) as mm;rewrite observers_ren in mm.
 pose proof (m _ B) as bb;rewrite cp_ren,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in bb.
 pose proof (m _ I) as ii;rewrite at_ren in ii;pose proof (m _ J) as jj;rewrite at_ren in jj.
 exact (other K (ren f p) binder bit (ren f s)(rn f k)(rn f a)(rn f b) l r mm bb e left right ii jj).
Qed.
Definition cases G p tag s t l (M:derives G (observers p))(T:derives G (Eq (source tag s) t))(L:derives G (Eq (stamp tag s) l))
 (IH:ArithmeticRankedOccurrenceInduction.mapped G property tag p s):derives G (at_code p t l).
Proof.
 apply introduce;intros J f k a b m aa bb;pose proof (m _ M) as mm;rewrite observers_ren in mm.
 pose proof (m _ T) as et;pose proof (m _ L) as el;cbn [rename_formula] in et,el;rewrite ArithmeticRankStampShiftFrame.source_rename in et;rewrite ArithmeticRankStampShiftFrame.stamp_rename in el.
 assert (recode:forall side value,derives J (cp (ren f p) side k (rn f t)(rn f l) value)->derives J (cp (ren f p) side k (source tag (ren f s))(stamp tag (ren f s)) value)).
 { intros side value B;destruct side;eapply ArithmeticFactTransport.transport;[|exact B| |exact B];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;assumption]. }
 destruct tag as [v|v|v].
 - exact (leaves _ (ren f p) v (ren f s) _ _ _ mm (recode false _ aa)(recode true _ bb)).
 - destruct IH as [i j];change (derives G (at_code p (s 2)(s 4))) in i;change (derives G (at_code p (s 3)(s 5))) in j;eapply (nodes J (ren f p) true v (ren f s) k a b);[exact mm|apply recode;exact aa|apply recode;exact bb| |];
   first [pose proof (m _ i) as w;rewrite at_ren in w;exact w|pose proof (m _ j) as w;rewrite at_ren in w;exact w].
 - destruct IH as [i j];change (derives G (at_code p (s 2)(s 4))) in i;change (derives G (at_code p (s 3)(s 5))) in j;eapply (nodes J (ren f p) false v (ren f s) k a b);[exact mm|apply recode;exact aa|apply recode;exact bb| |];
   first [pose proof (m _ i) as w;rewrite at_ren in w;exact w|pose proof (m _ j) as w;rewrite at_ren in w;exact w].
Qed.
Theorem agree G p d n t l g h k a b (M:derives G (model_at p))(C:derives G (observers p))(O:derives G (entry p d n t l g h))
 (A:derives G (cp p false k t l a))(B:derives G (cp p true k t l b)):derives G (Eq a b).
Proof.
 eapply (use G p t l k a b);[|exact A|exact B];eapply (ArithmeticRankedOccurrenceInduction.run G property p d n t l g h);[exact M| |exact O].
 intros J f m tag s d0 n0 t0 l0 g0 h0 bounds ed en et el eg eh guards raw ih old.
 eapply cases;[pose proof (m _ C) as cc;rewrite observers_ren in cc;exact cc|exact et|exact el|exact ih].
Qed.
End ArithmeticStampCopyFunctionality.
Print Assumptions ArithmeticStampCopyFunctionality.agree.
