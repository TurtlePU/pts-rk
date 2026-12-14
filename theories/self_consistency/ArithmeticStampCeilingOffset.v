(** Shifting any originally marked term preserves the numerical bound on
    all of its grades, even when every de Bruijn numeral changes. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBinaryConstructors ArithmeticRankStampShiftFrame ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankedSubstitutionNodeData ArithmeticRankedLabelCeiling ArithmeticRankedLabelViews ArithmeticOffsetShiftNodeView ArithmeticOffsetShiftCoherenceOperations ArithmeticOffsetVariableProvenance ArithmeticSelectedShiftRows ArithmeticSelectedGapSyntax ArithmeticStampCeilingRows ArithmeticStampCeilingOffsetSyntax ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticStampCeilingOffset.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticStampCeilingOffsetSyntax.ArithmeticStampCeilingOffsetSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation off:=ArithmeticSelectedGapSyntax.offset.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation children:=ArithmeticRankedLabelViews.children.
Local Abbreviation mapped:=ArithmeticRankedOccurrenceInduction.mapped.
Definition result r (s:fs) a b (i:nat):=match i with 2=>a|3=>match r with Leaf _=>s 3|_=>b end|_=>s i end.
Definition view G p r s k u (T:tables G p) (H:derives G (input p k (source r s) (stamp r s) u)):derives G (ArithmeticRankedLabelViews.row (p 12) (p 11) (p 8) r s).
Proof. apply ArithmeticRankedLabelViews.view;[exact (old_model T)|eapply and_left;exact H]. Defined.
Definition install G p r s k u a b (T:tables G p) (H:derives G (input p k (source r s) (stamp r s) u))
 (E:derives G (Eq u (source r (result r s a b)))) (C:derives G (children (p 10) (p 9) (p 8) r (result r s a b))):derives G (after p u (stamp r s)).
Proof.
 pose (q:=result r s a b);pose proof (view G p r s k u T H) as pr.
 assert (pay:derives G (Le (ArithmeticRankedLabelCeiling.query (p 8) (source r q) (stamp r s)) (p 9))).
 { eapply ArithmeticStampCeilingRows.pay;[exact (room T)|apply ArithmeticAdditionCancellation.extend_right| |].
   - eapply left_equality;[exact E|eapply transitive;[exact (ArithmeticSelectedShiftRows.arity_field _ _ _ _ _ (and_right _ _ _ H) 3)|unfold scalar;eapply transitive;apply ArithmeticDigitBounds.extend_left]].
   - eapply transitive;[exact (ArithmeticStampCeilingRows.bound _ _ _ _ _ _ 2 (and_left _ _ _ H))|unfold scalar;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]]. }
 assert (same:derives G (ArithmeticRankedLabelCeiling.actual (p 10) (p 9) (p 8) (source r q) (stamp r s))).
 { destruct r as [[]|[]|[]];match goal with |-derives _ (ArithmeticRankedLabelCeiling.actual _ _ _ (source ?k0 _) _)=>eapply (ArithmeticStampCeilingRows.install G (p 9) (p 10) (p 8) k0 q) end;first [exact (new_model T)|exact pay|eapply and_left;exact pr|eapply and_left;eapply and_right;exact pr|exact C]. }
 eapply ArithmeticFactTransport.transport;[|exact same];repeat split;first [apply eq_reflexivity|apply symmetry;exact E|exact tt].
Qed.
Definition mapped_move G p r s K f (v:ArithmeticSourceModelWitnesses.extends G K f) (D:mapped G motive r p s):mapped K motive r (ren f p) (ren f s).
Proof. destruct r as [[]|[]|[]];try exact tt;destruct D as [a b];pose proof (v _ a) as aa;pose proof (v _ b) as bb;cbn [ArithmeticRankedOccurrenceInduction.test motive] in aa,bb;rewrite action_ren in aa,bb;split;first [exact aa|exact bb]. Defined.
Definition leaves G p bit s k u (T:tables G p) (H:derives G (input p k (source (Leaf bit) s) (stamp (Leaf bit) s) u)):derives G (after p u (stamp (Leaf bit) s)).
Proof. destruct bit.
 - eapply (ArithmeticOffsetVariableProvenance.observe G (p 4) (p 5) (p 6) k (p 7) (s 2) u);[exact (operation T)|eapply and_right;exact H|].
   intros K f above i c m N ord E num;pose proof (m _ H) as hh;rewrite input_ren,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in hh;rewrite after_ren,ArithmeticRankStampShiftFrame.stamp_rename.
   exact (install K (ren f p) (Leaf true) (ren f s) (rn f k) (rn f u) c Zero (lift _ _ _ _ m T) hh E (eq_reflexivity _ Zero)).
 - exact (install G p (Leaf false) s k u (s 2) Zero T H (ArithmeticOffsetShiftCoherenceOperations.sort_value G (p 4) (p 5) (Succ(p 4)) (p 6) k (p 7) (s 2) u (operation T) (and_right _ _ _ H)) (eq_reflexivity _ Zero)).
Qed.
Definition assemble G p binding bit s k u a b (T:tables G p) (I:mapped G motive (shape binding bit) p s)
 (H:derives G (input p k (source (shape binding bit) s) (stamp (shape binding bit) s) u))
 (E:derives G (Eq u (binary (tag(node(shape binding bit))) a b))) (L:derives G (off p k (s 2) a)) (R:derives G (off p (next(node(shape binding bit)) k) (s 3) b)):
 derives G (after p u (stamp (shape binding bit) s)).
Proof. pose (r:=shape binding bit);pose (q:=node r);fold r q in H,E,R,I|-*.
 pose proof (view G p r s k u T H) as v;pose proof (and_right _ _ _ (and_right _ _ _ v)) as ch.
 eapply (install G p r s k u a b T H);[unfold r,q in *;destruct binding,bit;exact E|].
 assert (lc:derives G (after p a (s 4))) by (eapply (use G p (s 0) (s 1) (s 2) (s 4) (s 6) (first_flag r s) k a);[unfold r;destruct binding,bit;exact (fst I)|apply and_intro;[unfold r in ch;destruct binding,bit;exact (and_left _ _ _ ch)|exact L]]).
 assert (rc:derives G (after p b (s 5))) by (eapply (use G p (s 0) (next q (s 1)) (s 3) (s 5) (s 7) (second_flag r s) (next q k) b);[unfold r,q;destruct binding,bit;exact (snd I)|apply and_intro;[unfold r in ch;destruct binding,bit;exact (and_right _ _ _ ch)|exact R]]).
 unfold r;destruct binding,bit;apply and_intro;assumption.
Qed.
Definition nodes G p binding bit s k u (T:tables G p) (I:mapped G motive (shape binding bit) p s)
 (H:derives G (input p k (source (shape binding bit) s) (stamp (shape binding bit) s) u)):derives G (after p u (stamp (shape binding bit) s)).
Proof.
 pose (r:=shape binding bit);pose (q:=node r);assert (O:derives G (off p k (binary (tag q) (s 2) (s 3)) u)) by (destruct binding,bit;exact (and_right _ _ _ H)).
 eapply (eliminate 2 (p 4));[|exact (ArithmeticOffsetShiftNodeView.node_view G q (p 4) (p 5) (Succ(p 4)) (p 6) k (p 7) (s 2) (s 3) u (operation T) O)];unfold raise;rewrite after_ren,ArithmeticRankStampShiftFrame.stamp_rename.
 match goal with |-derives (?D::?J) _=>pose (f:=fun j=>2+j);pose (m:=ArithmeticSourceModelWitnesses.under_block 2 G (p 4) D);pose proof (here J D) as e end.
 pose proof (m _ H) as hh;rewrite input_ren,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in hh.
 exact (assemble _ (ren f p) binding bit (ren f s) _ _ (Var 1) (Var 0) (lift _ _ _ _ m T) (mapped_move _ _ _ _ _ _ m I) hh (and_left _ _ _ e) (and_left _ _ _ (and_right _ _ _ e)) (and_right _ _ _ (and_right _ _ _ e))).
Qed.
Definition literal G p r s k u (T:tables G p) (I:mapped G motive r p s) (H:derives G (input p k (source r s) (stamp r s) u)):derives G (after p u (stamp r s)).
Proof. destruct r as [b|b|b];[exact (leaves G p b s k u T H)|exact (nodes G p true b s k u T I H)|exact (nodes G p false b s k u T I H)]. Defined.
Definition local G p (T:tables G p):ArithmeticRankedOccurrenceInduction.local G motive p.
Proof. intros r s d n t l g h fields ed en et el eg eh tests data I O;eapply introduce;intros K f m k u H.
 pose proof (m _ et) as te;cbn [rename_formula] in te;rewrite ArithmeticRankStampShiftFrame.source_rename in te;pose proof (m _ el) as le;cbn [rename_formula] in le;rewrite ArithmeticRankStampShiftFrame.stamp_rename in le.
 assert (ih:derives K (input (ren f p) k (source r (ren f s)) (stamp r (ren f s)) u)).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact H]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact H]];repeat split;first [apply eq_reflexivity|apply symmetry;exact te|apply symmetry;exact le|exact tt]. }
 eapply ArithmeticFactTransport.transport;[|exact (literal K (ren f p) r (ren f s) k u (lift _ _ _ _ m T) (mapped_move _ _ _ _ _ _ m I) ih)];repeat split;first [apply eq_reflexivity|exact le|exact tt].
Defined.
Theorem preserve G p d n t l g h k u (M:derives G (model_at p)) (T:tables G p) (R:derives G (entry p d n t l g h)) (C:derives G (old p t l)) (O:derives G (off p k t u)):derives G (after p u l).
Proof. eapply (use G p d n t l g h k u);[eapply (ArithmeticRankedOccurrenceInduction.run G motive p);[exact M|intros K f mv;exact (local K (ren f p) (lift G p K f mv T))|exact R]|apply and_intro;assumption]. Qed.
End ArithmeticStampCeilingOffset.
Print Assumptions ArithmeticStampCeilingOffset.preserve.
