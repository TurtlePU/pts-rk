(** Bounded induction along a literal reverse digit history. The two needed
    predicates fix a term or locate it in a second history of arbitrary length. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticDigitSubstitution ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticNormalHistorySyntax ArithmeticNormalHistoryNodeSyntax ArithmeticWorkerBodyParallelProgram.
Module ArithmeticParallelHistoryInvariantSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution.
Inductive test:=Pinned (z:term)|Member (L M l:term).
Definition map_test f A:=match A with Pinned z=>Pinned (f z)|Member L M l=>Member (f L) (f M) (f l) end.
Definition check A u:=match A with Pinned z=>Eq u z|Member L M l=>
 BEx l (digitF (shift_term L) (Succ (shift_term M)) (Var 0) (shift_term u)) end.
Lemma check_bounded A u:bounded (check A u).
Proof. destruct A;[constructor|apply bounded_ex,digit_bounded]. Qed.
Lemma check_rename A u f:rename_formula f (check A u)=check (map_test (rename_term f) A) (rename_term f u).
Proof. destruct A;cbn [check map_test BEx rename_formula rename_term];[reflexivity|rewrite bounded_digit_rename;cbn [rename_term];rewrite !rename_shift;reflexivity]. Qed.
Lemma check_subst A u f:subst_formula f (check A u)=check (map_test (subst_term f) A) (subst_term f u).
Proof. destruct A;cbn [check map_test BEx subst_formula subst_term];[reflexivity|rewrite bounded_digit_subst;cbn [subst_term];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity]. Qed.
Lemma check_bind A g: map_test (subst_term (replace_zero g)) (map_test shift_term A)=A.
Proof. destruct A;cbn [map_test];rewrite !instantiate_shift_term;reflexivity. Qed.
Definition change G A x y (E:derives G (Eq x y)) (H:derives G (check A x)):derives G (check A y).
Proof. pose proof (eq_subst G x y (check (map_test shift_term A) (Var 0))) as F;unfold inst in F;rewrite !check_subst,!check_bind in F;exact (F E H). Defined.
Record config:=Config {carrier:term;table:term;depth:term;digits:term;length:term;endpoint:term;test_at:test}.
Definition maps f P:=Config (f (carrier P)) (f (table P)) (f (depth P)) (f (digits P)) (f (length P)) (f (endpoint P)) (map_test f (test_at P)).
Definition ren f:=maps (rename_term f).
Definition sub f:=maps (subst_term f).
Lemma ren_shift P f:ren (lift_rename f) (ren S P)=ren S (ren f P).
Proof. destruct P as [M T n L l z [a|b c d]];cbn [ren maps map_test carrier table depth digits length endpoint test_at];unfold ren,sub,maps;cbn [carrier table depth digits length endpoint test_at map_test];fold shift_term;rewrite !rename_shift;reflexivity. Qed.
Lemma one P u:sub (replace_zero u) (ren S P)=P.
Proof. destruct P as [M T n L l z [a|b c d]];cbn [ren sub maps map_test carrier table depth digits length endpoint test_at];unfold ren,sub,maps;cbn [carrier table depth digits length endpoint test_at map_test];fold shift_term;rewrite !instantiate_shift_term;reflexivity. Qed.
Lemma lifted P f:sub (lift_subst f) (ren S P)=ren S (sub f P).
Proof. destruct P as [M T n L l z [a|b c d]];cbn [ren sub maps map_test carrier table depth digits length endpoint test_at];unfold ren,sub,maps;cbn [carrier table depth digits length endpoint test_at map_test];fold shift_term;rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma onward P:sub next_subst (ren S P)=ren S P.
Proof. destruct P as [M T n L l z [a|b c d]];cbn [ren sub maps map_test carrier table depth digits length endpoint test_at];unfold ren,sub,maps;cbn [carrier table depth digits length endpoint test_at map_test];fold shift_term;rewrite !next_shift;reflexivity. Qed.
Definition digit P i u:=digitF (digits P) (Succ (carrier P)) i u.
Definition accepted P x y:=ArithmeticWorkerBodyParallelProgram.pass (carrier P) (table P) (depth P) x y.
Definition condition P i u:=Imp (Le i (length P)) (Imp (digit P i u) (Imp (check (test_at P) u) (check (test_at P) (endpoint P)))).
Definition at_index P i:=BAll (Exp (Succ (carrier P))) (condition (ren S P) (shift_term i) (Var 0)).
Definition property P:=at_index (ren S P) (Var 0).
Lemma condition_rename P i u f:rename_formula f (condition P i u)=condition (ren f P) (rename_term f i) (rename_term f u).
Proof. unfold condition,digit;cbn [rename_formula];rewrite !check_rename,bounded_digit_rename;reflexivity. Qed.
Lemma condition_subst P i u f:subst_formula f (condition P i u)=condition (sub f P) (subst_term f i) (subst_term f u).
Proof. unfold condition,digit;cbn [subst_formula];rewrite !check_subst,bounded_digit_subst;reflexivity. Qed.
Lemma at_rename P i f:rename_formula f (at_index P i)=at_index (ren f P) (rename_term f i).
Proof. unfold at_index,BAll;cbn [rename_formula rename_term];rewrite condition_rename,ren_shift,!rename_shift;reflexivity. Qed.
Lemma at_subst P i f:subst_formula f (at_index P i)=at_index (sub f P) (subst_term f i).
Proof. unfold at_index,BAll;cbn [subst_formula subst_term];rewrite condition_subst,lifted,!ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma property_inst P i:inst i (property P)=at_index P i.
Proof. unfold property,inst;rewrite at_subst,one;reflexivity. Qed.
Lemma property_next P:subst_formula next_subst (property P)=at_index (ren S P) (Succ (Var 0)).
Proof. unfold property;rewrite at_subst,onward;reflexivity. Qed.
Lemma at_bounded P i:bounded (at_index P i).
Proof. apply bounded_all,bounded_imp;[constructor|apply bounded_imp;[apply digit_bounded|apply bounded_imp;apply check_bounded]]. Qed.
Definition use_at G P i u (H:derives G (at_index P i)) (I:derives G (Le i (length P))) (D:derives G (digit P i u)) (C:derives G (check (test_at P) u)):derives G (check (test_at P) (endpoint P)).
Proof.
 pose proof (all_elim G _ u H) as A;unfold inst in A;cbn [subst_formula subst_term replace_zero] in A;rewrite condition_subst,one,!instantiate_shift_term in A.
 pose proof (ArithmeticNormalHistoryNodeSyntax.digit_range G (digits P) (Succ (carrier P)) i u D) as B.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ A B) I) D) C).
Defined.
End ArithmeticParallelHistoryInvariantSyntax.
