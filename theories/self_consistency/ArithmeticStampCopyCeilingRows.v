(** Surviving source nodes keep their original root and domain grades.
    At a hit the replacement is the actual offset of the original argument. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRankStampShiftFrame ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData ArithmeticRankedSubstitutionVariable ArithmeticSubstitutionVariableGuards ArithmeticOffsetShiftProgram ArithmeticOperationLeaves ArithmeticStampCopyProgram ArithmeticSelectedGapSyntax ArithmeticStampCopyViews ArithmeticRankedLabelCeiling ArithmeticRankedLabelViews ArithmeticStampCeilingRows ArithmeticStampCeilingOffsetSyntax ArithmeticStampCeilingOffset ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax ArithmeticStampCopyCeilingSyntax ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticStampCopyCeilingRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticStampCopyLexicalStorage.ArithmeticStampCopyLexicalStorage ArithmeticStampCopyCeilingSyntax.ArithmeticStampCopyCeilingSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation children:=ArithmeticRankedLabelViews.children.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation rn:=rename_term.
Definition result r (s:fs) x y a b (i:nat):=match i with 2=>x|3=>match r with Leaf _=>s 3|_=>y end|4=>a|5=>b|_=>s i end.
Definition install G p r s k j x u a x1 x2 l b (C:ceilings G p) (H:derives G (input p (s 1) (source r s) (stamp r s) k j x u a))
 (E:derives G (Eq u (source r (result r s x1 x2 l b)))) (S:derives G (Eq (stamp r (result r s x1 x2 l b)) a))
 (L:derives G (children (p 42) (p 41) (p 36) r (result r s x1 x2 l b))):derives G (out p u a).
Proof.
 pose (q:=result r s x1 x2 l b);pose proof (ArithmeticRankedLabelViews.view G (p 37) (p 38) (p 36) r s (body_model C) (and_right _ _ _ H)) as old.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ H))) as z;pose proof (and_left _ _ _ z) as op;pose proof (and_right _ _ _ z) as cp.
 assert (paid:derives G (Le (ArithmeticRankedLabelCeiling.query (p 36) (source r q) (stamp r q)) (p 41))).
 { eapply ArithmeticStampCeilingRows.pay;[eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact (room C)]|apply ArithmeticAdditionCancellation.extend_right| |].
   - eapply left_equality;[exact E|eapply transitive;[exact (ArithmeticStampCopyLexicalSyntax.raw_bound _ _ _ _ _ _ op 3)|unfold scalar;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]]].
   - eapply left_equality;[apply symmetry;exact S|eapply transitive;[exact (ArithmeticStampCopyLexicalSyntax.copy_bound _ _ _ _ _ _ cp 4)|unfold scalar;eapply transitive;apply ArithmeticDigitBounds.extend_left]]. }
 assert (G0:derives G (Le (grade r q) (p 36))) by (destruct r as [[]|[]|[]];exact (and_left _ _ _ old)).
 assert (D0:derives G (Le (ArithmeticRankedLabelCeiling.domain r q) (p 36))) by (destruct r as [[]|[]|[]];exact (and_left _ _ _ (and_right _ _ _ old))).
 eapply ArithmeticFactTransport.transport;[|exact (ArithmeticStampCeilingRows.install G (p 41) (p 42) (p 36) r q (new_model C) paid G0 D0 L)];repeat split;first [apply eq_reflexivity|apply symmetry;exact E|exact S|exact tt].
Qed.
Definition argument G p j x (T:tables G p) (C:ceilings G p) (O:derives G (shifted p j x)):derives G (out p x (p 18)).
Proof.
 pose (q:=arg_slots p j);eapply (ArithmeticStampCeilingOffset.preserve G q (p 26) (p 19) (p 17) (p 18) (p 27) (p 28) Zero x);[exact (arg_rank T)| |exact (arg_stamp T)|exact (arg_bound C)|exact O].
 constructor;[exact (arg_model C)|exact (new_model C)|exact (offset T)|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact (room C)]].
Qed.
Definition retained G p s k j x u a (higher:bool) v name (T:tables G p) (C:ceilings G p) (H:derives G (input p (s 1) (source (Leaf true) s) (s 3) k j x u a))
 (N:derives G (raw (p 5) (Succ(p 4)) Natural [s 2;if higher then Succ v else v])) (B:derives G (if higher then Le k v else Le (Succ v) k)) (E:derives G (Eq u (unary TVar name))):derives G (out p u a).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ H)))) as cp.
 assert (neq:derives G (Not (Eq (if higher then Succ v else v) k))) by (apply imp_intro;destruct higher;[eapply ArithmeticSubstitutionVariableGuards.strict_equal;[apply under,ArithmeticSuccessorDeductions.successor_monotone;exact B|apply symmetry,here]|eapply ArithmeticSubstitutionVariableGuards.strict_equal;[apply under;exact B|apply here]]).
 exact (install G p (Leaf true) s k j x u a name Zero Zero Zero C H E (ArithmeticStampCopyViews.retained_variable G (p 20) (p 21) (p 34) (p 35) (p 4) (p 5) (p 18) k (s 2) (s 3) a _ (copy_syntax T) (syntax T) (copy_model T) cp N neq) (eq_reflexivity _ Zero)).
Qed.
Theorem leaf G p bit s k j x u a (T:tables G p) (C:ceilings G p) (H:derives G (input p (s 1) (source (Leaf bit) s) (stamp (Leaf bit) s) k j x u a)):derives G (out p u a).
Proof.
 pose proof (and_right _ _ _ (and_left _ _ _ H)) as z;pose proof (and_left _ _ _ z) as off;pose proof (and_right _ _ _ z) as q;pose proof (and_left _ _ _ q) as op;pose proof (and_right _ _ _ q) as cp.
 destruct bit;[|exact (install G p (Leaf false) s k j x u a (s 2) Zero Zero Zero C H (ArithmeticOperationLeaves.substitution_sort_value G (p 4) (p 5) (Succ(p 4)) k x (s 2) u (syntax T) op) (ArithmeticStampCopyViews.sort G (p 20) (p 21) (p 34) (p 35) (p 18) k (s 2) Zero a (copy_model T) cp) (eq_reflexivity _ Zero))].
 eapply (ArithmeticRankedSubstitutionVariable.indices G (p 4) (p 5) k x (s 2) u);[exact (syntax T)|exact op| |].
 - intros K f above v name m N B num E;pose proof (m _ H) as hh;rewrite input_ren,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in hh;rewrite out_ren.
   exact (retained K (ren f p) (ren f s) _ _ _ _ _ above v name (ArithmeticStampCopyLexicalStorage.lift _ _ _ _ m T) (lift _ _ _ _ m C) hh N B E).
 - intros K f m N E;pose proof (m _ cp) as d;unfold copied in d;rewrite ArithmeticStampCopyProgram.copied_rename,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in d.
   pose (tt:=ArithmeticStampCopyLexicalStorage.lift _ _ _ _ m T);pose (p':=ren f p);pose proof (ArithmeticStampCopyViews.selected_variable K (p' 20) (p' 21) (p' 34) (p' 35) (p' 4) (p' 5) (p' 18) (rn f k) (rn f (s 2)) (rn f (s 3)) (rn f a) (copy_syntax tt) (syntax tt) (copy_model tt) d N) as e.
   pose proof (m _ off) as of0;unfold shifted in of0;rewrite ArithmeticOffsetShiftProgram.fact_rename in of0;rewrite out_ren;eapply ArithmeticFactTransport.transport;[|exact (argument K p' (rn f j) (rn f x) tt (lift _ _ _ _ m C) of0)];repeat split;first [apply eq_reflexivity|exact E|exact e|exact tt].
Qed.
End ArithmeticStampCopyCeilingRows.
Print Assumptions ArithmeticStampCopyCeilingRows.leaf.
