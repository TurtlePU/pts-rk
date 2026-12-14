(** Structural shift cases. Under a lambda or Pi the recursive call uses the
    actual successor cutoff and depth from the original shift clause. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticClauseAssignments ArithmeticNormalConstructors ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticScopeViews ArithmeticOperationLeaves ArithmeticShiftVariableShape ArithmeticShiftNodeView ArithmeticCallBounds ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampShiftSyntax ArithmeticRankStampShiftInstall ArithmeticRankStampShiftFrame.
Module ArithmeticRankStampShiftNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankStampShiftSyntax.ArithmeticRankStampShiftSyntax ArithmeticRankStampShiftFrame.ArithmeticRankStampShiftFrame.
Local Abbreviation fs:=(nat->term).
Definition out p k s u:=entry (side p true) (s 0) (Succ(s 1)) u (stamp k s) (grade k s) (flag k).
Lemma out_rename p k s u f:rename_formula f (out p k s u)=out (ren f p) k (ren f s) (rename_term f u).
Proof. unfold out,entry;rewrite fact_rename,stamp_rename,grade_rename,flag_rename;reflexivity. Qed.
Definition scope_eq G p n u v (E:derives G (Eq u v)) (S:derives G (scoped p n u)):derives G (scoped p n v).
Proof. eapply ArithmeticFactTransport.transport;[|exact S];split;[apply eq_reflexivity|split;[exact E|exact tt]]. Defined.
Definition effect_size G p k t u (F:derives G (moved p k t u)):derives G (Le u (width p)).
Proof. eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 3)) Shift [k;t;u] 2 F)|eapply and_right;exact (budgets G p)]. Defined.
Definition shape (binder rule:bool):=if binder then Binder rule else Application rule.
Definition right_sc G p q n b (H:derives G (scoped p (next q (Succ n)) b)):derives G (scoped p (Succ (next q n)) b).
Proof. destruct q;exact H. Defined.
Definition children G p mode bit s t j u x y (F:state G p (shape mode bit) s t)
 (C:derives G (scoped p (Succ (s 1)) u))
 (D:derives G (Le u (width p))) (E:derives G (Eq u (binary (tag (node (shape mode bit))) x y)))
 (A:derives G (moved p j (s 2) x)) (B:derives G (moved p (next (node (shape mode bit)) j) (s 3) y)):
 derives G (out p (shape mode bit) s u).
Proof.
 set (k:=shape mode bit);set (q:=node k);fold k q in F,E,B|-*.
 pose proof (ArithmeticScopeViews.node_children G q (p 3) (p 2) (Succ(s 1)) x y (snd (fst (models F))) (scope_eq G p _ _ _ E C)) as sc.
 assert (eqhead:derives G (Eq (binary (tag q) (s 2) (s 3)) t)) by (unfold q,k;destruct mode,bit;exact (code F)).
 assert (L:left G k (side p false) s) by (unfold k;destruct mode,bit;exact (fst (premises F))).
 assert (R:right G k (side p false) s) by (unfold k;destruct mode,bit;exact (snd (premises F))).
 pose proof (child G p t (s 2) (s 0) (s 1) (s 4) (s 6) (first_flag k s) j x (prior F)
  (right_equality _ _ _ _ eqhead (first_bound _ (tag q) _ _)) L A (and_left _ _ _ sc)) as h1.
 pose proof (child G p t (s 3) (s 0) (next q (s 1)) (s 5) (s 7) (second_flag k s) (next q j) y (prior F)
  (right_equality _ _ _ _ eqhead (second_bound _ (tag q) _ _)) R B (right_sc G p q (s 1) y (and_right _ _ _ sc))) as h2.
 eapply (ArithmeticRankStampShiftInstall.install G p k s x y u (models F) (locals F) (effect_size _ _ _ _ _ A) (effect_size _ _ _ _ _ B) D);[unfold k;destruct mode,bit;apply symmetry;exact E|exact (witness F)|exact (tests F)|].
 unfold k,q in *;destruct mode,bit;split;[exact h1|exact h2|exact h1|exact h2|exact h1|exact h2|exact h1|exact h2].
Defined.
Definition node_case G p mode bit s t j u (F:state G p (shape mode bit) s t) (H:derives G (moved p j (source (shape mode bit) s) u))
 (C:derives G (scoped p (Succ(s 1)) u)):derives G (out p (shape mode bit) s u).
Proof.
 set (k:=shape mode bit);set (q:=node k);fold k in H,F|-*.
 assert (hh:derives G (moved p j (binary (tag q) (s 2) (s 3)) u)) by (unfold q,k;destruct mode,bit;exact H).
 pose proof (ArithmeticShiftNodeView.node_view G q (p 3) (p 2) j (s 2) (s 3) u (snd (fst (models F))) hh) as h.
 eapply (eliminate 2 (p 3));[|exact h];unfold raise;rewrite out_rename.
 match goal with |-derives (?T::?J) _=>pose proof (here J T) as obs;pose (f:=fun i=>2+i);pose (m:=ArithmeticSourceModelWitnesses.under_block 2 G (p 3) T) end.
 pose proof (m _ C) as cc;unfold scoped in cc;rewrite ArithmeticCheckerFacts.fact_rename in cc.
 eapply (children _ (ren f p) mode bit (ren f s) (rename_term f t) (rename_term f j) (rename_term f u) (Var 1) (Var 0));[exact (lift _ _ _ _ _ _ f m F)|exact cc|exact (m _ (effect_size G p j _ _ H))|eapply and_left;exact obs|eapply and_left;eapply and_right;exact obs|do 2 eapply and_right;exact obs].
Defined.
Definition leaf G p bit s t j u a (F:state G p (Leaf bit) s t) (H:derives G (moved p j (source (Leaf bit) s) u)) (C:derives G (scoped p (Succ(s 1)) u))
 (X:derives G (Le a (width p))) (E:derives G (Eq u (unary (ArithmeticNormalConstructors.leaf_tag bit) a))):derives G (out p (Leaf bit) s u).
Proof. eapply (ArithmeticRankStampShiftInstall.install G p (Leaf bit) s a Zero u (models F) (locals F) X (zero _ _) (effect_size _ _ _ _ _ H));[apply symmetry;exact E|exact (witness F)|exact (tests F)|exact (scope_eq _ _ _ _ _ E C)]. Defined.
Definition sort_case G p s t j u (F:state G p (Leaf false) s t) (H:derives G (moved p j (source (Leaf false) s) u)) (C:derives G (scoped p (Succ(s 1)) u)):derives G (out p (Leaf false) s u).
Proof. eapply leaf;[exact F|exact H|exact C|eapply transitive;[apply (locals F 2);repeat constructor|apply ArithmeticCallBounds.forget_successor;eapply and_left;exact (budgets G p)]|eapply ArithmeticOperationLeaves.shift_sort_value;[exact (snd (fst (models F)))|exact H]]. Defined.
Definition var_case G p s t j u (F:state G p (Leaf true) s t) (H:derives G (moved p j (source (Leaf true) s) u)) (C:derives G (scoped p (Succ(s 1)) u)):derives G (out p (Leaf true) s u).
Proof.
 pose proof (ArithmeticShiftVariableShape.variable_view G (p 3) (p 2) j (s 2) u (snd (fst (models F))) H) as sh.
 eapply (eliminate 1 (p 3));[|exact sh];unfold raise;rewrite out_rename.
 match goal with |-derives (?T::?J) _=>pose (f:=fun i=>1+i);pose (m:=ArithmeticSourceModelWitnesses.under_block 1 G (p 3) T) end.
 pose proof (m _ H) as hh;unfold moved in hh;rewrite ArithmeticCheckerFacts.fact_rename in hh;cbn [map] in hh;rewrite source_rename in hh.
 pose proof (m _ C) as cc;unfold scoped in cc;rewrite ArithmeticCheckerFacts.fact_rename in cc.
 eapply (leaf _ (ren f p) true (ren f s) (rename_term f t) (rename_term f j) (rename_term f u) (Var 0) (lift _ _ _ _ _ _ f m F) hh cc);[eapply transitive;[apply under;eapply (ArithmeticClauseAssignments.variable_bound 1 (p 3) G 0);repeat constructor|eapply and_right;exact (budgets _ (ren f p))]|apply here].
Defined.
End ArithmeticRankStampShiftNodes.
Print Assumptions ArithmeticRankStampShiftNodes.node_case.
