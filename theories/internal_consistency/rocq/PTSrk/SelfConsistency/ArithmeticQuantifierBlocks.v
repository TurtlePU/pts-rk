(** Fresh-variable blocks for the literal clause quantifiers. These are logical
    deduction combinators, independent of the checker or semantic invariant. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticFormulaSubstitution ArithmeticDomainSyntax ArithmeticDomainDeductions ArithmeticLogicalDeductions
  ArithmeticTraceSyntax ArithmeticClauseFormula.
Module ArithmeticQuantifierBlocks.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution
  ArithmeticDomainSyntax.ArithmeticDomainSyntax ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticTraceSyntax.ArithmeticTraceSyntax
  ArithmeticClauseFormula.ArithmeticClauseFormula.
Fixpoint alls n A:=match n with 0=>A|S n=>All (alls n A) end.
Fixpoint exists_block n A:=match n with 0=>A|S n=>Ex (exists_block n A) end.
Definition raise n A:=rename_formula (fun i=>n+i) A.
Definition raise_context n G:=map (raise n) G.
Lemma raise_zero A : raise 0 A=A.
Proof. unfold raise;rewrite <-variables_substitution;apply subst_formula_identity. Qed.
Lemma raise_next n A : raise n (shift_formula A)=raise (S n) A.
Proof. unfold raise,shift_formula;rewrite rename_formula_comp;apply rename_formula_ext;
  intro i;apply Nat.add_succ_r. Qed.
Lemma raise_context_zero G : raise_context 0 G=G.
Proof. unfold raise_context;induction G;cbn [map];rewrite ?raise_zero,?IHG;reflexivity. Qed.
Lemma raise_context_next n G : raise_context n (map shift_formula G)=raise_context (S n) G.
Proof. unfold raise_context;rewrite map_map;apply map_ext;apply raise_next. Qed.
Lemma block_exists_succ n A : exists_block n (Ex A)=Ex (exists_block n A).
Proof. induction n;cbn [exists_block];congruence. Qed.
Lemma literal_exists n A : functional (exists_n n A)=exists_block n (functional A).
Proof. revert A;induction n;intro A;cbn [exists_n exists_block];[reflexivity|rewrite IHn;apply block_exists_succ]. Qed.
Definition fresh_block n : forall G A,derives G (alls n A)->derives (raise_context n G) A.
Proof.
  induction n;intros G A H.
  - rewrite raise_context_zero;exact H.
  - rewrite <-raise_context_next;apply IHn;exact (fresh_all G _ H).
Defined.
Definition eliminate_block n : forall G A B,
  derives (A::raise_context n G) (raise n B)->
  derives G (exists_block n A)->derives G B.
Proof.
  induction n;intros G A B H K.
  - rewrite raise_context_zero,raise_zero in H.
    exact (imp_elim _ _ _ (imp_intro _ _ _ H) K).
  - eapply ex_elim;[exact K|].
    eapply IHn;[|apply here].
    rewrite raise_next;apply (weaken (A::raise_context (S n) G));[|exact H].
    intros X HX.
    change (In X (A::raise n (exists_block n A)::raise_context n (map shift_formula G))).
    rewrite raise_context_next;cbn [In] in *;tauto.
Defined.
End ArithmeticQuantifierBlocks.
Print Assumptions ArithmeticQuantifierBlocks.fresh_block.
Print Assumptions ArithmeticQuantifierBlocks.eliminate_block.
