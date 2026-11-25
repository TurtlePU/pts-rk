(** Recover the exact source grade for a retained variable and the full
    argument decoration at a selected occurrence. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticCallBounds ArithmeticOperationLeaves ArithmeticSubstitutionVariableGuards ArithmeticRankedSubstitutionVariable ArithmeticRankStampShiftFrame ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSelectedStampViews ArithmeticSelectedLowerLeaves ArithmeticStampCopyViews ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax ArithmeticStampCopyLexicalFrame ArithmeticStampCopyLexicalRows ArithmeticStampCopyLexicalLeafRows ArithmeticStampCopyArgumentOrigin ArithmeticSelectedUpper ArithmeticSelectedUpperSyntax ArithmeticSelectedLowerFrame ArithmeticStampCopyAmbientSyntax ArithmeticStampCopyOriginalLeaves.
Module ArithmeticStampCopyAmbientLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticStampCopyLexicalStorage.ArithmeticStampCopyLexicalStorage ArithmeticStampCopyAmbientSyntax.ArithmeticStampCopyAmbientSyntax.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation rows:=ArithmeticStampCopyLexicalLeafRows.bounds.
Definition argument G p j x (T:tables G p) (A:derives G (ambient p)) (O:derives G (shifted p j x)):derives G (out p j x (p 18)).
Proof. pose (q:=arg p j (p 8));eapply (ArithmeticSelectedUpper.prove G q (p 26) (p 19) (p 17) (p 18) (p 27) (p 28) Zero (p 36) x);[exact (arg_rank T)| |exact (arg_stamp T)|].
 - constructor;[exact (gap_tables _ _ _ _ T (and_left _ _ _ (and_right _ _ _ A)))|exact (arg_select T)|exact (arg_syntax T)|exact (syntax T)].
 - apply and_intro;[apply zero|apply and_intro;[eapply and_left;exact A|apply and_intro;[do 2 eapply and_right;exact A|exact O]]].
Qed.
Definition hit G p n c l k j x u a (T:tables G p) (H:derives G (input p n (unary TVar c) l k j x u a)) (N:derives G (raw (p 5) (Succ(p 4)) Natural [c;k])) (E:derives G (Eq x u)):derives G (out p j u a).
Proof.
 pose proof (and_left _ _ _ H) as ctr;pose proof (and_right _ _ _ ctr) as z;pose proof (and_left _ _ _ z) as off;pose proof (and_right _ _ _ (and_right _ _ _ z)) as cp.
 pose proof (ArithmeticStampCopyViews.selected_variable G (p 20) (p 21) (p 34) (p 35) (p 4) (p 5) (p 18) k c l a (copy_syntax T) (syntax T) (copy_model T) cp N) as same.
 eapply (ArithmeticStampCopyLexicalFrame.update G false p j (index p j) x u (p 18) a E same);eapply argument;[exact T|eapply and_left;eapply and_right;exact H|exact off].
Qed.
Definition sort G p n c k j x u a (T:tables G p) (H:derives G (input p n (unary TSort c) Zero k j x u a)):derives G (out p j u a).
Proof.
 pose proof (and_left _ _ _ H) as ctr;pose proof (and_right _ _ _ ctr) as z;pose proof (and_left _ _ _ z) as off;pose proof (and_right _ _ _ z) as z';pose proof (and_left _ _ _ z') as op;pose proof (and_right _ _ _ z') as cp.
 pose proof (ArithmeticOperationLeaves.substitution_sort_value G (p 4) (p 5) (Succ(p 4)) k x c u (syntax T) op) as e;pose proof (ArithmeticStampCopyViews.sort G (p 20) (p 21) (p 34) (p 35) (p 18) k c Zero a (copy_model T) cp) as s.
 assert (B:rows G p false j c Zero) by (constructor;[exact (ArithmeticStampCopyLexicalRows.depth _ _ _ _ off)|eapply left_equality;[exact e|exact (ArithmeticStampCopyLexicalRows.raw_field _ _ _ _ _ _ op 3)]|apply zero]).
 eapply (ArithmeticStampCopyLexicalFrame.update G false p j (index p j) _ _ _ _ (symmetry _ _ _ e) s).
 pose proof (bounds _ _ _ _ _ _ _ _ _ _ H) as bb;exact (ArithmeticStampCopyLexicalLeafRows.sort G p j (index p j) c T B (and_left _ _ _ bb) (and_right _ _ _ bb)).
Defined.
Definition above G p n c l k j x u a v name (T:tables G p) (H:derives G (input p n (unary TVar c) l k j x u a))
 (B:rows G p true j name l) (N:derives G (raw (p 5) (Succ(p 4)) Natural [c;Succ v])) (V:derives G (raw (p 5) (Succ(p 4)) Natural [name;v])):derives G (targetS p j (index p j) (unary TVar name) l (p 8)).
Proof.
 pose (i:=index p j);pose proof (bounds _ _ _ _ _ _ _ _ _ _ H) as prices;pose proof (and_right _ _ _ H) as pr;pose proof (and_right _ _ _ (and_right _ _ _ pr)) as prior.
 eapply (ArithmeticSelectedLowerLeaves.compare G v i);intros K mv o C.
 assert (B':rows K p true j name l) by (destruct B;constructor;apply mv;assumption).
 pose (use:=ArithmeticStampCopyLexicalLeafRows.variable K p j i name v l o (ArithmeticStampCopyOriginalLeaves.extend G p K mv T) B' (mv _ (and_left _ _ _ prices)) (mv _ (and_right _ _ _ prices))).
 destruct o;apply use;first [exact C|exact (mv _ V)|idtac].
 - assert (ni:derives K (raw (p 5) (Succ(p 4)) Natural [c;Succ i])) by (eapply ArithmeticFactTransport.transport;[|exact (mv _ N)];repeat split;first [apply successor;exact C|apply eq_reflexivity|exact tt]).
   exact (ArithmeticSelectedStampViews.variable_across K (p 11) (p 12) (p 13) (p 14) (p 4) (p 5) n (Succ i) c l (p 8) (mv _ (body_syntax T)) (mv _ (syntax T)) (mv _ (body_select T)) (mv _ prior) ni).
 - eapply ArithmeticFactTransport.transport;[|exact (mv _ V)];repeat split;first [exact C|apply eq_reflexivity|exact tt].
Defined.
Definition retained G p n c l k j x u a (higher:bool) v name (T:tables G p) (H:derives G (input p n (unary TVar c) l k j x u a))
 (N:derives G (raw (p 5) (Succ(p 4)) Natural [c;if higher then Succ v else v])) (C:derives G (if higher then Le k v else Le (Succ v) k))
 (V:derives G (raw (p 5) (Succ(p 4)) Natural [name;v])) (E:derives G (Eq u (unary TVar name))):derives G (out p j u a).
Proof.
 pose proof (and_left _ _ _ H) as ctr;pose proof (and_right _ _ _ ctr) as z;pose proof (and_left _ _ _ z) as off;pose proof (and_right _ _ _ z) as z';pose proof (and_left _ _ _ z') as op;pose proof (and_right _ _ _ z') as cp.
 assert (neq:derives G (Not (Eq (if higher then Succ v else v) k))).
 { apply imp_intro;destruct higher;[eapply ArithmeticSubstitutionVariableGuards.strict_equal;[apply under,ArithmeticSuccessorDeductions.successor_monotone;exact C|apply symmetry,here]|eapply ArithmeticSubstitutionVariableGuards.strict_equal;[apply under;exact C|apply here]]. }
 pose proof (ArithmeticStampCopyViews.retained_variable G (p 20) (p 21) (p 34) (p 35) (p 4) (p 5) (p 18) k c l a _ (copy_syntax T) (syntax T) (copy_model T) cp N neq) as s.
 assert (B:rows G p true j name l) by (constructor;[exact (ArithmeticStampCopyLexicalRows.depth _ _ _ _ off)|eapply left_equality;[exact E|exact (ArithmeticStampCopyLexicalRows.raw_field _ _ _ _ _ _ op 3)]|exact (ArithmeticStampCopyLexicalRows.copy_field _ _ _ _ _ _ cp 3)]).
 eapply (ArithmeticStampCopyLexicalFrame.update G false p j (index p j) _ _ _ _ (symmetry _ _ _ E) s).
 destruct higher;[exact (above _ _ _ _ _ _ _ _ _ _ _ _ T H B N V)|].
 pose proof (bounds _ _ _ _ _ _ _ _ _ _ H) as prices;eapply (ArithmeticStampCopyLexicalLeafRows.variable G p j (index p j) name v l Lt T B (and_left _ _ _ prices) (and_right _ _ _ prices));[eapply transitive;[exact C|eapply and_left;do 2 eapply and_right;exact H]|exact V].
Defined.
Theorem run G p bit s k j x u a (T:tables G p) (H:derives G (input p (s 1) (source (Leaf bit) s) (stamp (Leaf bit) s) k j x u a)):derives G (out p j u a).
Proof.
 destruct bit;[|exact (sort _ _ _ _ _ _ _ _ _ T H)].
 pose proof (and_left _ _ _ H) as ctr;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ctr))) as op.
 eapply (ArithmeticRankedSubstitutionVariable.indices G (p 4) (p 5) k x (s 2) u);[exact (syntax T)|exact op| |].
 - intros K f higher v name mv N C V E;pose proof (mv _ H) as h;rewrite input_ren,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in h;rewrite out_ren;eapply (retained K (ren f p) _ _ _ _ _ _ _ _ higher v name (lift G p K f mv T) h N C V E).
 - intros K f mv N E;pose proof (mv _ H) as h;rewrite input_ren,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in h;rewrite out_ren;eapply (hit K (ren f p) _ _ _ _ _ _ _ _ (lift G p K f mv T) h N E).
Qed.
End ArithmeticStampCopyAmbientLeaves.
Print Assumptions ArithmeticStampCopyAmbientLeaves.run.
