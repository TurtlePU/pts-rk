(** Substitution identities shared by the two bounded quantifiers and by
    ground equality replacement. All substitutions preserve source rank. *)
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
Import FirstOrder FunctionalSyntax.
Unset Implicit Arguments.
Lemma after_ren {a b c} (u:Fin a->Fin b) (v:Fin b->term c) t :
  tsubst v (trename u t) = tsubst (fun i=>v(u i)) t.
Proof. induction t; cbn;congruence. Qed.
Lemma ren_after {a b c} (u:Fin a->term b) (v:Fin b->Fin c) t :
  trename v (tsubst u t) = tsubst (fun i=>trename v (u i)) t.
Proof. induction t;cbn;congruence. Qed.
Lemma terms {a b c} (u:Fin a->term b) (v:Fin b->term c) t :
  tsubst v (tsubst u t) = tsubst (fun i=>tsubst v (u i)) t.
Proof. induction t;cbn;congruence. Qed.
Lemma lifted {a b c} (u:Fin a->term b) (v:Fin b->term c) i :
  tsubst (lift_sub v) (lift_sub u i) = lift_sub (fun j=>tsubst v (u j)) i.
Proof. dependent elimination i;[reflexivity|]. cbn [lift_sub fin_match].
 rewrite after_ren,ren_after. apply tsubst_ext. reflexivity. Qed.
Theorem formulas {a b c} (u:Fin a->term b) (v:Fin b->term c) p :
  fsubst v (fsubst u p) = fsubst (fun i=>tsubst v (u i)) p.
Proof.
 revert b c u v;induction p;intros;cbn [fsubst];rewrite ?terms,?IHp,?IHp1,?IHp2;try reflexivity;
 f_equal;apply fsubst_ext,lifted.
Qed.
Definition digits {n} m (v:Fin n->nat) := fun i=>@numeral m (v i).
Definition add_digit {n} (v:Fin n->nat) x := fin_match x v.
Lemma body {n m} (v:Fin n->nat) i (p:formula(S n)) :
 instantiate (fsubst (lift_sub (digits m v)) p) (numeral i)=fsubst (digits m (add_digit v i)) p.
Proof. unfold instantiate;rewrite formulas;apply fsubst_ext. intros j;dependent elimination j;[reflexivity|].
 cbn [lift_sub fin_match];rewrite instance_shift_term;reflexivity. Qed.
Lemma weaken_body {n m} (u:Fin n->term m) t :
  tsubst (lift_sub u) (trename fsucc t) = trename fsucc (tsubst u t).
Proof. rewrite after_ren,ren_after. apply tsubst_ext;reflexivity. Qed.
Lemma identity_term {n} (t:term n) v (same:forall i,v i=variable i):tsubst v t=t.
Proof. induction t; cbn; congruence. Qed.
Lemma identity_formula {n} (p:formula n) : forall v, (forall i,v i=variable i)->fsubst v p=p.
Proof.
 induction p;intros v same;cbn [fsubst]; rewrite ?identity_term by exact same;
 rewrite ?IHp1,?IHp2 by exact same; try reflexivity.
 all:f_equal;apply IHp;intro i;dependent elimination i;[reflexivity|cbn[lift_sub fin_match];now rewrite same].
Qed.
Lemma at_new_name {m} (p:formula (S m)) :
 instantiate (fsubst (lift_sub (fun i:Fin m=>variable(fsucc i))) p) (variable fzero) = p.
Proof. unfold instantiate;rewrite formulas;apply identity_formula. intro i;dependent elimination i;reflexivity. Qed.
Print Assumptions formulas.
Print Assumptions body.
