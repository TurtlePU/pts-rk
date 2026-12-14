(** Recover the exact source grade for a retained variable and the full
    argument decoration at a selected occurrence. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticCallBounds ArithmeticOperationLeaves ArithmeticSubstitutionVariableGuards ArithmeticRankedSubstitutionVariable ArithmeticRankStampShiftFrame ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSelectedStampViews ArithmeticSelectedLowerLeaves ArithmeticStampCopyViews ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax ArithmeticStampCopyLexicalFrame ArithmeticStampCopyLexicalRows ArithmeticStampCopyLexicalLeafRows ArithmeticStampCopyArgumentOrigin.
Module ArithmeticStampCopyOriginalLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticStampCopyLexicalStorage.ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax.ArithmeticStampCopyLexicalSyntax.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation rows:=ArithmeticStampCopyLexicalLeafRows.bounds.
Definition extend G p K (v:forall X,derives G X->derives K X) (T:tables G p):tables K p.
Proof. destruct T;constructor;first [apply v;assumption|intros J f w j x y;eapply advance0;[intros A a;apply w,v;exact a]]. Defined.
Definition select_bounds G p n t l k j i x u a (H:derives G (input false p n t l k j i x u a)):derives G (And (Le i (scalar p)) (Le (p 8) (scalar p))).
Proof.
 pose proof (and_right _ _ _ H) as pr;pose proof (and_left _ _ _ H) as z;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ z))) as op.
 apply and_intro;[eapply transitive;[apply ArithmeticCallBounds.forget_successor;eapply and_left;exact pr|exact (ArithmeticStampCopyLexicalRows.raw_field _ _ _ _ _ _ op 0)]|eapply transitive;[eapply and_left;do 2 eapply and_right;exact pr|apply ArithmeticStampCopyLexicalRows.old]].
Defined.
Definition sort G mode p n c k j i x u a (T:tables G p) (H:derives G (input mode p n (unary TSort c) Zero k j i x u a)):derives G (out mode p j i u a).
Proof.
 pose proof (and_left _ _ _ H) as ctr;pose proof (and_right _ _ _ ctr) as z;pose proof (and_left _ _ _ z) as off;pose proof (and_right _ _ _ z) as z';pose proof (and_left _ _ _ z') as op;pose proof (and_right _ _ _ z') as cp.
 pose proof (ArithmeticOperationLeaves.substitution_sort_value G (p 4) (p 5) (Succ(p 4)) k x c u (syntax T) op) as e;pose proof (ArithmeticStampCopyViews.sort G (p 20) (p 21) (p 34) (p 35) (p 18) k c Zero a (copy_model T) cp) as s.
 assert (B:rows G p false j c Zero) by (constructor;[exact (ArithmeticStampCopyLexicalRows.depth _ _ _ _ off)|eapply left_equality;[exact e|exact (ArithmeticStampCopyLexicalRows.raw_field _ _ _ _ _ _ op 3)]|apply zero]).
 eapply (ArithmeticStampCopyLexicalFrame.update G mode p j i _ _ _ _ (symmetry _ _ _ e) s);destruct mode.
 - exact (ArithmeticStampCopyLexicalLeafRows.guard G p false j c Zero T B).
 - pose proof (select_bounds _ _ _ _ _ _ _ _ _ _ _ H) as b;exact (ArithmeticStampCopyLexicalLeafRows.sort G p j i c T B (and_left _ _ _ b) (and_right _ _ _ b)).
Defined.
Definition below G p n c l k j i x u a v name (T:tables G p) (H:derives G (input false p n (unary TVar c) l k j i x u a))
 (B:rows G p true j name l) (N:derives G (raw (p 5) (Succ(p 4)) Natural [c;v])) (V:derives G (raw (p 5) (Succ(p 4)) Natural [name;v])):derives G (targetS p j i (unary TVar name) l (p 8)).
Proof.
 pose proof (select_bounds _ _ _ _ _ _ _ _ _ _ _ H) as prices;pose proof (and_right _ _ _ H) as pr;pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pr))) as prior.
 eapply (ArithmeticSelectedLowerLeaves.compare G v i);intros K mv o C.
 assert (B':rows K p true j name l) by (destruct B;constructor;apply mv;assumption).
 pose (use:=ArithmeticStampCopyLexicalLeafRows.variable K p j i name v l o (extend G p K mv T) B' (mv _ (and_left _ _ _ prices)) (mv _ (and_right _ _ _ prices))).
 destruct o;apply use;first [exact C|exact (mv _ V)|idtac].
 - assert (ni:derives K (raw (p 5) (Succ(p 4)) Natural [c;i])) by (eapply ArithmeticFactTransport.transport;[|exact (mv _ N)];repeat split;first [exact C|apply eq_reflexivity|exact tt]).
   exact (ArithmeticSelectedStampViews.variable_across K (p 11) (p 12) (p 13) (p 14) (p 4) (p 5) n i c l (p 8) (mv _ (body_syntax T)) (mv _ (syntax T)) (mv _ (body_select T)) (mv _ prior) ni).
 - eapply ArithmeticFactTransport.transport;[|exact (mv _ V)];repeat split;first [exact C|apply eq_reflexivity|exact tt].
Defined.
Definition retained G mode p n c l k j i x u a (higher:bool) v name (T:tables G p) (H:derives G (input mode p n (unary TVar c) l k j i x u a))
 (N:derives G (raw (p 5) (Succ(p 4)) Natural [c;if higher then Succ v else v])) (C:derives G (if higher then Le k v else Le (Succ v) k))
 (V:derives G (raw (p 5) (Succ(p 4)) Natural [name;v])) (E:derives G (Eq u (unary TVar name))):derives G (out mode p j i u a).
Proof.
 pose proof (and_left _ _ _ H) as ctr;pose proof (and_right _ _ _ ctr) as z;pose proof (and_left _ _ _ z) as off;pose proof (and_right _ _ _ z) as z';pose proof (and_left _ _ _ z') as op;pose proof (and_right _ _ _ z') as cp.
 assert (neq:derives G (Not (Eq (if higher then Succ v else v) k))).
 { apply imp_intro;destruct higher;[eapply ArithmeticSubstitutionVariableGuards.strict_equal;[apply under,ArithmeticSuccessorDeductions.successor_monotone;exact C|apply symmetry,here]|eapply ArithmeticSubstitutionVariableGuards.strict_equal;[apply under;exact C|apply here]]. }
 pose proof (ArithmeticStampCopyViews.retained_variable G (p 20) (p 21) (p 34) (p 35) (p 4) (p 5) (p 18) k c l a _ (copy_syntax T) (syntax T) (copy_model T) cp N neq) as s.
 assert (B:rows G p true j name l) by (constructor;[exact (ArithmeticStampCopyLexicalRows.depth _ _ _ _ off)|eapply left_equality;[exact E|exact (ArithmeticStampCopyLexicalRows.raw_field _ _ _ _ _ _ op 3)]|exact (ArithmeticStampCopyLexicalRows.copy_field _ _ _ _ _ _ cp 3)]).
 eapply (ArithmeticStampCopyLexicalFrame.update G mode p j i _ _ _ _ (symmetry _ _ _ E) s);destruct mode;[exact (ArithmeticStampCopyLexicalLeafRows.guard G p true j name l T B)|].
 destruct higher;[|exact (below _ _ _ _ _ _ _ _ _ _ _ _ _ T H B N V)].
 pose proof (select_bounds _ _ _ _ _ _ _ _ _ _ _ H) as prices;eapply (ArithmeticStampCopyLexicalLeafRows.variable G p j i name v l Gt T B (and_left _ _ _ prices) (and_right _ _ _ prices));[eapply transitive;[eapply and_left;eapply and_right;exact H|exact C]|exact V].
Defined.
Theorem run G mode p bit s k j i x u a (T:tables G p) (H:derives G (input mode p (s 1) (source (Leaf bit) s) (stamp (Leaf bit) s) k j i x u a)):derives G (out mode p j i u a).
Proof.
 destruct bit;[|exact (sort _ _ _ _ _ _ _ _ _ _ _ T H)].
 pose proof (and_left _ _ _ H) as ctr;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ctr))) as op.
 eapply (ArithmeticRankedSubstitutionVariable.indices G (p 4) (p 5) k x (s 2) u);[exact (syntax T)|exact op| |].
 - intros K f higher v name mv N C V E;pose proof (mv _ H) as h;rewrite input_rename,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in h;rewrite out_rename;eapply (retained K mode (ren f p) _ _ _ _ _ _ _ _ _ higher v name (lift G p K f mv T) h N C V E).
 - intros K f mv N E;pose proof (mv _ H) as h;rewrite input_rename,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in h;rewrite out_rename;eapply (ArithmeticStampCopyArgumentOrigin.hit K mode (ren f p) _ _ _ _ _ _ _ _ _ (lift G p K f mv T) h N E).
Qed.
End ArithmeticStampCopyOriginalLeaves.
Print Assumptions ArithmeticStampCopyOriginalLeaves.run.
