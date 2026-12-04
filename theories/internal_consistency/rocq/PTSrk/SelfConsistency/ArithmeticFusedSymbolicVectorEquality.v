(** Transport any arithmetic formula under provably equal values of its
    finite tuple of free fields, using the existing one-variable equality
    substitution rule once per coordinate. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaSubstitution
 ArithmeticSubstitutionComposition ArithmeticFusedSymbolicVectorClock.
Module ArithmeticFusedSymbolicVectorEquality.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation value:=ArithmeticFusedSymbolicVectorClock.value.
Definition mix cut (s v:nat->term)i:=if i <? cut then v i else s i.
Definition hole cut (s v:nat->term)i:=if i =? cut then Var 0 else shift_term(mix cut s v i).
Lemma insert_old n s v A:inst (s n)(subst_formula (hole n s v)A)=subst_formula (mix n s v)A.
Proof. unfold inst;rewrite ArithmeticSubstitutionComposition.formula_comp;apply ArithmeticFormulaSubstitution.subst_formula_ext;intro i;unfold hole.
 destruct (i =? n)eqn:h;[apply Nat.eqb_eq in h;subst i;unfold mix;rewrite Nat.ltb_irrefl;reflexivity|apply ArithmeticEquality.instantiate_shift_term]. Qed.
Lemma insert_new n s v A:inst (v n)(subst_formula (hole n s v)A)=subst_formula (mix (S n)s v)A.
Proof. unfold inst;rewrite ArithmeticSubstitutionComposition.formula_comp;apply ArithmeticFormulaSubstitution.subst_formula_ext;intro i;unfold hole.
 destruct(i =? n)eqn:h;[apply Nat.eqb_eq in h;subst i;unfold mix;rewrite (proj2 (Nat.ltb_lt n(S n)) ltac:(lia));reflexivity|].
 rewrite ArithmeticEquality.instantiate_shift_term;unfold mix;apply Nat.eqb_neq in h;destruct(i <? n)eqn:l;
 [apply Nat.ltb_lt in l;rewrite (proj2(Nat.ltb_lt i(S n))ltac:(lia))|apply Nat.ltb_ge in l;rewrite (proj2(Nat.ltb_ge i(S n))ltac:(lia))];reflexivity. Qed.
Definition prefix G n s v A (eqs:forall i,i<n->derives G (Eq(s i)(v i)))(h:derives G (subst_formula s A)):derives G (subst_formula (mix n s v) A).
Proof. induction n as [|n prev].
 - erewrite ArithmeticFormulaSubstitution.subst_formula_ext;[exact h|intro i;unfold mix;destruct i;reflexivity].
 - rewrite <-insert_new;eapply eq_subst;[apply eqs;lia|rewrite insert_old;apply prev;intros;apply eqs;lia].
Qed.
Definition transport G k A params s v (eqs:forall i,i<k->derives G (Eq(s i)(v i)))(h:derives G (value k A params s)):derives G (value k A params v).
Proof.
 pose (a:=ArithmeticFusedSymbolicVectorClock.assignment k params s). pose (b:=ArithmeticFusedSymbolicVectorClock.assignment k params v).
 assert (pr:forall i,i<k->derives G (Eq(a i)(b i))) by (intros i hk;unfold a,b,ArithmeticFusedSymbolicVectorClock.assignment;rewrite (proj2 (Nat.ltb_lt i k)hk);apply eqs,hk).
 pose (done:=prefix G k a b A pr h). eapply (eq_rect _ (derives G) done);apply ArithmeticFormulaSubstitution.subst_formula_ext;intro i;
 unfold mix,a,b,ArithmeticFusedSymbolicVectorClock.assignment;destruct(i <? k);reflexivity.
Qed.
End ArithmeticFusedSymbolicVectorEquality.
Print Assumptions ArithmeticFusedSymbolicVectorEquality.transport.
