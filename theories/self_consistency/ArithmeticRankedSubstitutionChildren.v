(** Project the selected-variable test and the two underlying raw
    substitutions into the constructor's actual recursive hypotheses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors ArithmeticScopeViews ArithmeticSelectedStampViews ArithmeticRankStampShiftFrame ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionBounds ArithmeticRankedSubstitutionRequest ArithmeticRankedSubstitutionNodeData.
Module ArithmeticRankedSubstitutionChildren.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedSubstitutionResult.ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSyntax.ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionFrame.ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionBounds.ArithmeticRankedSubstitutionBounds ArithmeticRankedSubstitutionRequest.ArithmeticRankedSubstitutionRequest ArithmeticRankedSubstitutionNodeData.ArithmeticRankedSubstitutionNodeData.
Local Abbreviation nd:=ArithmeticRankedRedexCases.node.
Local Abbreviation st:=ArithmeticRankedSubstitutionRequest.node.
Local Abbreviation op:=ArithmeticRankedSubstitutionResult.output.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation checker:=ArithmeticSubstitutionBinaryConstructors.link.
Definition local_left p r s m a:=op p m a (s 6) (first_flag r s).
Definition local_right p r s m b:=op p (next (nd r) m) b (s 7) (second_flag r s).
Lemma flag1_rename r s f:rename_term f (first_flag r s)=first_flag r (ren f s).
Proof. destruct r as [[]|[]|[]];reflexivity. Qed.
Lemma flag2_rename r s f:rename_term f (second_flag r s)=second_flag r (ren f s).
Proof. destruct r as [[]|[]|[]];reflexivity. Qed.
Lemma right_rename p r s m b f:rename_formula f (local_right p r s m b)=local_right (ren f p) r (ren f s) (rename_term f m) (rename_term f b).
Proof. unfold local_right;rewrite output_rename,next_rename,flag2_rename;reflexivity. Qed.
Lemma left_payload_rename p r s m a l h f:rename_formula f (left p r s m a l h)=left (ren f p) r (ren f s) (rename_term f m) (rename_term f a) (rename_term f l) (rename_term f h).
Proof. unfold left;rewrite payload_rename,flag1_rename;reflexivity. Qed.
Theorem child_inputs G p binding bit s k j m x u a b y (F:request G p (shape binding bit) s k j m x u)
 (E:derives G (Eq u (binary (tag(nd(shape binding bit))) a b)))
 (LK:derives G (checker (nd(shape binding bit)) (p 14) (Succ(p 13)) x y))
 (L:derives G (replaced p k x (s 2) a)) (V:derives G (replaced p (next (nd(shape binding bit)) k) y (s 3) b)):
 let q:=nd (shape binding bit) in derives G (And (input p (s 0) (s 1) (s 2) (s 4) k j m x a) (input p (s 0) (next q (s 1)) (s 3) (s 5) (next q k) (next q j) (next q m) y b)).
Proof.
 set (r:=shape binding bit);set (q:=nd r);fold r q in F,E,LK,L,V|-*.
 pose (R:=setup(st F));pose proof (ArithmeticScopeViews.node_children G q (p 7) (p 6) m a b (scope_model R) (scope_eq G p m u _ E (ArithmeticRankedSubstitutionRequest.scope F))) as sc.
 assert (sel:derives G (And (chosen p (s 1) k (s 2) (s 4)) (chosen p (next q (s 1)) (next q k) (s 3) (s 5)))).
 { unfold r,q;destruct binding.
   - destruct bit;[eapply (ArithmeticSelectedStampViews.binder _ _ _ _ _ _ _ _ _ _ _ _ _ _ true)|eapply (ArithmeticSelectedStampViews.binder _ _ _ _ _ _ _ _ _ _ _ _ _ _ false)];[exact (selection_model R)|exact (selected F)|exact (selection_model R)|exact (selected F)].
   - eapply ArithmeticSelectedStampViews.application;[exact (selection_model R)|exact (selected F)]. }
 assert (im:derives G (shifted p (next q j) y)).
 { unfold q,r;destruct binding.
   - assert (dim:derives G (Le (Succ(s 1)) (p 0))).
     { destruct bit;destruct (premises(st F)) as [f g];apply reflects;first [exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 0)) Context [s 0;Succ(s 1);s 3;s 5;s 7;s 9] 1 g)]. }
     destruct bit;eapply next_now;[exact R|eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact (offset_depth F)|exact dim]|exact (argument F)|exact LK|exact R|eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact (offset_depth F)|exact dim]|exact (argument F)|exact LK].
   - eapply ArithmeticFactTransport.transport;[|exact (argument F)];repeat split;first [exact LK|apply eq_reflexivity|exact tt]. }
 apply and_intro.
 - apply and_intro;[exact (cap F)|apply and_intro;[exact (offset_depth F)|apply and_intro;[eapply and_left;exact sel|apply and_intro;[exact (argument F)|apply and_intro;[exact L|eapply and_left;exact sc]]]]].
 - apply and_intro;[exact (cap F)|apply and_intro;[destruct q;first [apply ArithmeticSuccessorDeductions.successor_monotone;exact (offset_depth F)|exact (offset_depth F)]|apply and_intro;[eapply and_right;exact sel|apply and_intro;[exact im|apply and_intro;[exact V|eapply and_right;exact sc]]]]].
Qed.
Theorem infer G p binding bit s k j m x u a b y (F:request G p (shape binding bit) s k j m x u)
 (E:derives G (Eq u (binary (tag(nd(shape binding bit))) a b)))
 (LK:derives G (checker (nd(shape binding bit)) (p 14) (Succ(p 13)) x y))
 (L:derives G (replaced p k x (s 2) a)) (V:derives G (replaced p (next (nd(shape binding bit)) k) y (s 3) b)):
 derives G (And (local_left p (shape binding bit) s m a) (local_right p (shape binding bit) s m b)).
Proof.
 set (r:=shape binding bit);set (q:=nd r);fold r q in F,E,LK,L,V|-*.
 pose proof (child_inputs G p binding bit s k j m x u a b y F E LK L V) as inputs.
 assert (left_ih:derives G (action p (s 0) (s 1) (s 2) (s 4) (s 6) (first_flag r s))) by (unfold r;destruct binding,bit;exact (fst (children(st F)))).
 assert (right_ih:derives G (action p (s 0) (next q (s 1)) (s 3) (s 5) (s 7) (second_flag r s))) by (unfold q,r;destruct binding,bit;exact (snd (children(st F)))).
 apply and_intro;[eapply use;[exact left_ih|eapply and_left;exact inputs]|eapply use;[exact right_ih|eapply and_right;exact inputs]].
Qed.
End ArithmeticRankedSubstitutionChildren.
Print Assumptions ArithmeticRankedSubstitutionChildren.infer.
