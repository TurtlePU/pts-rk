(** The local ordinal facts used in the induction. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Pi1Limits Require Import ForwardDeduction.
From Hw Require Export HInterpretation MM0PrimitiveEquality.
Import ListNotations.
Set Implicit Arguments.

Definition nat_at i := h_instance h_nat_template [Var i].
Definition vars (xs:list nat) := map Var xs.
Definition name xs i := List.nth i xs 0.
Lemma named_instance p xs :
 h_instance p (vars xs) = ren (name xs) p.
Proof.
 rewrite ren_as_subst. apply subst_ext. intro i. revert i;induction xs;
 intros [|i];cbn [h_slots vars map name nth];auto.
Qed.
Lemma transport G p xs ys (wp:formula_wf TH p=true)
 (eqs:forall i,h_context_derives G (Eq (Var (name xs i)) (Var (name ys i))))
 (row:h_context_derives G (h_instance p (vars xs))) :
 h_context_derives G (h_instance p (vars ys)).
Proof.
 rewrite named_instance in *. exact (HC_mp (proj1 (mmc_formula_ren_equivalent p wp
   (name xs) (name ys) eqs)) row).
Qed.

Lemma successor_member G i j (s:h_context_derives G (successor (Var i) (Var j))) :
 h_context_derives G (mem (Var i) (Var j)).
Proof.
 use_at s i eqv. eapply HC_mp;[exact (mmc_iff_right eqv)|].
 apply choose_left;[apply mmc_eq_refl;reflexivity|reflexivity].
Qed.

Lemma same_successor G i a b
 (left:h_context_derives G (successor (Var i) (Var a)))
 (right:h_context_derives G (successor (Var i) (Var b))) :
 h_context_derives G (Eq (Var a) (Var b)).
Proof.
 assert (ext:Provable TH (extensionality_formula (Var a)(Var b))) by
   (apply D_Ax with (a:=HExt (Var a)(Var b));reflexivity).
 eapply HC_mp;[apply mmc_iff_right,HC_theorem,ext|].
 all_h. use_at left 0 lhs. use_at right 0 rhs.
 apply pair.
 - intro_h x. exact (HC_mp (mmc_iff_right rhs) (HC_mp (mmc_iff_left lhs) x)).
 - intro_h x. exact (HC_mp (mmc_iff_right lhs) (HC_mp (mmc_iff_left rhs) x)).
Qed.

Lemma same_predecessor G i j a b
 (eq:h_context_derives G (Eq (Var i)(Var j)))
 (left:h_context_derives G (successor (Var i) (Var a)))
 (right:h_context_derives G (successor (Var j) (Var b))) :
 h_context_derives G (Eq (Var a) (Var b)).
Proof.
 eapply same_successor;[|exact right].
 change (h_context_derives G (h_instance h_succ_template (vars [j;a]))).
 eapply transport with (xs:=[i;a]);[reflexivity| |exact left].
 intros [|[|n]];cbn [name nth];[exact eq|apply mmc_eq_refl;reflexivity|].
 destruct n;apply mmc_eq_refl;reflexivity.
Qed.

Lemma natural_cases G i (n:h_context_derives G (nat_at i)) :
 h_context_derives G (Or (Ex (And h_ordinal_template (successor (Var 0)(Var (S i)))))
                         (empty (Var i))).
Proof.
 unfold nat_at in n. pose proof (mmc_and_right n) as parts.
 use_at parts i branches. eapply HC_mp;[exact branches|].
 apply h_context_weaken;[reflexivity|apply mmc_eq_refl;reflexivity].
Qed.

Lemma natural_member G i j (n:h_context_derives G (nat_at i))
 (inside:h_context_derives G (mem (Var j)(Var i))) : h_context_derives G (nat_at j).
Proof.
 unfold nat_at in *. pose proof (mmc_and_left n) as ordinal.
 pose proof (mmc_and_right n) as discrete.
 pose proof (mmc_and_left ordinal) as trans.
 pose proof (mmc_and_right ordinal) as inherited.
 use_at trans j sub0. pose proof (HC_mp sub0 inside) as sub.
 use_at inherited j member_trans. pose proof (HC_mp member_trans inside) as own_trans.
 apply pair.
 - apply pair;[exact own_trans|].
   all_h. intro_h below. use_at sub 0 subrow. use_at inherited 0 atrow.
   exact (HC_mp atrow (HC_mp subrow below)).
 - all_h. intro_h before. use_at discrete 0 atrow.
   eapply HC_mp;[exact atrow|].
   apply choose_left;[|reflexivity].
   case_h before which.
   + use_at sub 0 subrow. exact (HC_mp subrow which).
   + eapply (@transport _ (mem (Var 0)(Var 1)) [S j;S i] [0;S i]);
       [reflexivity| |exact inside].
     intros [|[|k]];cbn [name nth];[apply mmc_eq_sym,which|apply mmc_eq_refl;reflexivity|].
     destruct k;apply mmc_eq_refl;reflexivity.
Qed.
Print Assumptions natural_member.

Lemma same_empty G i j (a:h_context_derives G (empty (Var i)))
 (b:h_context_derives G (empty (Var j))) : h_context_derives G (Eq (Var i) (Var j)).
Proof.
 assert (ext:Provable TH (extensionality_formula (Var i)(Var j))) by
   (apply D_Ax with (a:=HExt (Var i)(Var j));reflexivity).
 eapply HC_mp;[apply mmc_iff_right,HC_theorem,ext|]. all_h.
 use_at a 0 aa. use_at b 0 bb. apply pair;intro_h hx.
all: eapply mmc_contradiction;[exact hx|assumption|reflexivity].
Qed.
