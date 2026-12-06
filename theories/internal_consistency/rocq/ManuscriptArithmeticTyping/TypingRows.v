(** Introduce any of the six typing rules, and their literal syntax,
    telescope, grade and neutral-head premises, in the same finite table. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticClauseFormula ArithmeticClauseInvariant
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornConstruction ArithmeticHornInstanceSyntax
 ArithmeticLocalAssignments ArithmeticHornProofs ArithmeticLogicalDeductions ArithmeticEquality ArithmeticSuccessorDeductions
 ArithmeticTypedVariable ArithmeticContextInsertionSyntax ArithmeticCallSyntax.
From ManuscriptArithmeticEquations Require EquationProgram EquationRows.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition slot k := match k with
 | erase_sort=>0|erase_var=>1|erase_pi=>2|erase_lam=>3|erase_app=>4
 | neutral_sort=>5|neutral_var=>6|neutral_pi=>7|neutral_app=>8|grade_zero=>9|grade_next=>10
 | ctx_nil=>11|ctx_cons=>12|ax_sort=>13|ax_var=>14|ax_pi=>15|intro_lam=>16|elim_app=>17|conversion=>18 end.
Definition arity k := match k with
 | erase_sort=>4|erase_var=>3|erase_pi=>13|erase_lam|erase_app=>5
 | neutral_sort|neutral_var=>1|neutral_pi|neutral_app|grade_zero=>2|grade_next=>4
 | ctx_nil=>0|ctx_cons=>7|ax_sort=>5|ax_var=>7|ax_pi=>13|intro_lam=>12|elim_app=>15|conversion=>11 end.
Lemma member k : nth_error TypingProgram.program (slot k)=Some (TypingProgram.clause k).
Proof. destruct k;reflexivity. Qed.
Lemma width k : ArithmeticClauseFormula.local_count (body (TypingProgram.clause k))=arity k.
Proof. destruct k;vm_compute;reflexivity. Qed.
Definition condition k (a:nat->term) := match k with erase_var=>Le (Succ (a 2)) (a 0)|_=>Eq Zero Zero end.
Lemma codes_sub xs f : subst_term f (codes xs)=codes (map (subst_term f) xs).
Proof. induction xs;cbn [codes map];[reflexivity|now rewrite ArithmeticCallSyntax.pair_subst,IHxs]. Qed.
Lemma lit_sub c f : subst_term f (literal c)=literal c.
Proof. induction c;cbn [literal];[apply ArithmeticCallSyntax.numeral_subst|now rewrite ArithmeticCallSyntax.pair_subst,IHc1,IHc2]. Qed.
Lemma nat_sub n f : subst_term f (nc n)=nc n. Proof. apply lit_sub. Qed.
Lemma atom_sub t f : subst_term f (atom t)=atom t. Proof. apply ArithmeticCallSyntax.numeral_subst. Qed.
Local Opaque invoke unary binary codes nc atom ArithmeticTreeCodes.pair_term.
Local Ltac subst_nodes :=
 cbv beta iota zeta delta [head_row recursive_rows original EquationProgram.request er wf typing raw_eq
   neutral grade_at number shifted rank plus3 prod dummy tuple universe pi_code sort var ap lam TypingProgram.extend
   node arity fst snd map List.app];
 repeat first [rewrite ArithmeticCallSyntax.invoke_subst|rewrite ArithmeticContextInsertionSyntax.binary_subst|
  rewrite ArithmeticTypedVariable.unary_subst|rewrite codes_sub|rewrite nat_sub|rewrite atom_sub|
  progress cbn [subst_term ArithmeticLocalAssignments.assign Nat.ltb Nat.leb map fst snd]].
Theorem install G V R m H k a (M:derives G(TypingProgram.model V R m H))
 (B:forall i,i<arity k -> derives G(Le (a i) V))
 (C:derives G(EquationRows.rows H (Succ V) (recursive_rows k a)))
 (O:derives G(EquationRows.rows R m (original k a)))
 (T:derives G(condition k a))
 (P:derives G(Le (EquationProgram.request (head_row k a)) V)) :
 derives G(fact H (Succ V) (fst (head_row k a)) (snd (head_row k a))).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G TypingProgram.program (TypingProgram.clause k)
    (slot k) V R m H (Succ V) a);
 [apply member|exact M|rewrite width;exact B| | | | |apply ArithmeticSuccessorDeductions.successor_monotone,P].
 - change (derives G (Eq (subst_term (ArithmeticLocalAssignments.assign (ArithmeticClauseFormula.local_count
     (body (TypingProgram.clause k))) a) (EquationProgram.request (head_row k Var))) (EquationProgram.request (head_row k a)))).
   rewrite width;destruct k;subst_nodes;apply eq_reflexivity.
 - destruct k;try apply eq_reflexivity;apply and_intro;[exact T|apply eq_reflexivity].
 - rewrite inner,width;pose proof (EquationRows.values _ _ _ _ C) as D;destruct k;try exact D;subst_nodes;exact D.
 - rewrite outer,width;pose proof (EquationRows.values _ _ _ _ O) as D;destruct k;try exact D;subst_nodes;exact D.
Qed.
(** Every written equation rule remains available at its original fields. *)
Theorem equation G V R m H k a (M : derives G (TypingProgram.model V R m H))
 (B : forall i,i<EquationRows.arity k -> derives G (Le (a i) V))
 (C : derives G (EquationRows.rows H (Succ V) (EquationProgram.child k a)))
 (S : derives G (EquationRows.rows R m (EquationProgram.syntax k a)))
 (P : derives G (Le (invoke (EquationProgram.operation k) (EquationProgram.fields k a)) V)) :
 derives G (fact H (Succ V) (EquationProgram.operation k) (EquationProgram.fields k a)).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G TypingProgram.program (EquationProgram.clause k)
  (19+EquationRows.position k) V R m H (Succ V) a);
 [change (nth_error EquationProgram.program (EquationRows.position k)=Some (EquationProgram.clause k));apply EquationRows.slot|
 exact M|rewrite EquationRows.width;exact B| | | | |apply ArithmeticSuccessorDeductions.successor_monotone,P].
 - destruct k;repeat match goal with p:EquationProgram.parent|-_=>destruct p end;apply eq_reflexivity.
 - destruct k;repeat match goal with p:EquationProgram.parent|-_=>destruct p end;apply eq_reflexivity.
 - pose proof (EquationRows.values _ _ _ _ C) as D;destruct k;repeat match goal with p:EquationProgram.parent|-_=>destruct p end;exact D.
 - pose proof (EquationRows.values _ _ _ _ S) as D;destruct k;repeat match goal with p:EquationProgram.parent|-_=>destruct p end;exact D.
Qed.
Print Assumptions install.
Print Assumptions equation.
