(** Simultaneous transport of a finite tuple of EA arguments. Only the
    original one-variable equality elimination is used. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFinitePointEquality.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Record predicate:=Predicate {
 form:fs->fs->formula;
 stable:forall p q x y,(forall i,p i=q i)->(forall i,x i=y i)->form p x=form q y;
 substituted:forall p x f,subst_formula f (form p x)=form (sub f p) (sub f x)
}.
Definition merged k (x y:fs) i:=if i <? k then y i else x i.
Definition hole k (x:fs) i:=if Nat.eqb i k then Var 0 else shift_term (x i).
Definition put k (x:fs) t i:=if Nat.eqb i k then t else x i.
Lemma instantiate A p x k t:inst t (form A (ren S p) (hole k x))=form A p (put k x t).
Proof. unfold inst;rewrite substituted;apply stable;[intro i;apply instantiate_shift_term|intro i;unfold sub,hole,put;destruct (Nat.eqb i k);[reflexivity|apply instantiate_shift_term]]. Qed.
Definition swap G A p x k t u (E:derives G (Eq t u)) (F:derives G (form A p (put k x t))):derives G (form A p (put k x u)).
Proof. pose proof (eq_subst G t u (form A (ren S p) (hole k x))) as z;rewrite !instantiate in z;exact (z E F). Defined.
Definition prefix G A p x y k (E:forall i,i<k->derives G (Eq (x i) (y i))) (F:derives G (form A p x)):derives G (form A p (merged k x y)).
Proof.
 induction k as [|k IH];[exact F|].
 pose (z:=merged k x y);assert (z0:derives G (form A p (put k z (x k)))).
 { rewrite (stable A _ p _ z (fun _=>eq_refl));[apply IH;intros i e;apply E;lia|].
   intros i;unfold put,z,merged;destruct (Nat.eqb_spec i k) as [->|ne];[rewrite Nat.ltb_irrefl;reflexivity|reflexivity]. }
 pose proof (swap G A p z k (x k) (y k) (E k (Nat.lt_succ_diag_r k)) z0) as z1.
 rewrite (stable A _ p _ (merged (S k) x y) (fun _=>eq_refl)) in z1;[exact z1|].
 intro i;unfold put,z,merged;destruct (Nat.eqb_spec i k), (Nat.ltb_spec0 i k), (Nat.ltb_spec0 i (S k));first [reflexivity|subst;reflexivity|lia].
Defined.
Theorem transport G A p x y k (E:forall i,i<k->derives G (Eq (x i) (y i))) (outside:forall i,k<=i->x i=y i) (F:derives G (form A p x)):derives G (form A p y).
Proof. pose proof (prefix G A p x y k E F) as q;rewrite (stable A _ p _ y (fun _=>eq_refl)) in q;[exact q|];intro i;unfold merged;destruct (Nat.ltb_spec0 i k);first [reflexivity|apply outside;lia]. Qed.
End ArithmeticFinitePointEquality.
Print Assumptions ArithmeticFinitePointEquality.transport.
