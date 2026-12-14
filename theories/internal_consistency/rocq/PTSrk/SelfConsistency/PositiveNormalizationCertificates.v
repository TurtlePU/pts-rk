(** Independent finite certificates for the ORIGINAL positive SN/SNx/WHR_SN
    rules. The unindexed trees contain only constructor data and child trees.
    Their Boolean verifier takes the original annotated term separately; it
    neither stores a semantic proof nor assumes normalization or typing.

    Expansion computes its literal target by original substitution and
    function-position wrapping. Product fields, lambda annotations and beta
    arguments retain their own normalization certificates. No theorem here
    constructs certificates from arbitrary original typing derivations. *)
From Stdlib Require Import Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import SN.

Module PositiveNormalizationCertificates.

Inductive NCert : Type :=
| NAtomic : ACert -> NCert
| NLambda : NCert -> NCert -> NCert
| NExpand : WCert -> NCert -> NCert
with ACert : Type :=
| ASort : ACert
| AVar : ACert
| AProduct : NCert -> NCert -> ACert
| AApplication : ACert -> NCert -> ACert
with WCert : Type :=
| WBeta : NCert -> NCert -> WCert
| WFunction : WCert -> WCert.

Scheme ncert_induction := Induction for NCert Sort Prop
with acert_induction := Induction for ACert Sort Prop
with wcert_induction := Induction for WCert Sort Prop.
Combined Scheme certificates_induction from
  ncert_induction, acert_induction, wcert_induction.

Fixpoint witness_target {n} (t:Term nat n) (w:WCert) : option(Term nat n) :=
  match w with
  | WBeta _ _ =>
      match t with app (lam A b) u => Some(subst b u) | _ => None end
  | WFunction v =>
      match t with
      | app f u => option_map (fun g => app g u) (witness_target f v)
      | _ => None
      end
  end.

Fixpoint checkN {n} (t:Term nat n) (d:NCert) {struct d} : bool :=
  match d with
  | NAtomic a => checkA t a
  | NLambda da db =>
      match t with lam A b => checkN A da && checkN b db | _ => false end
  | NExpand w q =>
      match witness_target t w with
      | Some u => checkW t w && checkN u q
      | None => false
      end
  end
with checkA {n} (t:Term nat n) (d:ACert) {struct d} : bool :=
  match d with
  | ASort => match t with 𝓤 _ => true | _ => false end
  | AVar => match t with var _ => true | _ => false end
  | AProduct da db =>
      match t with Π A B => checkN A da && checkN B db | _ => false end
  | AApplication df du =>
      match t with app f u => checkA f df && checkN u du | _ => false end
  end
with checkW {n} (t:Term nat n) (d:WCert) {struct d} : bool :=
  match d with
  | WBeta da du =>
      match t with
      | app (lam A b) u => checkN A da && checkN u du
      | _ => false
      end
  | WFunction w => match t with app f u => checkW f w | _ => false end
  end.

Lemma checkN_atomic n(t:Term nat n)a : checkN t(NAtomic a)=checkA t a.
Proof. reflexivity. Qed.
Lemma checkN_lambda n(A:Term nat n)b da db :
  checkN(lam A b)(NLambda da db)=checkN A da && checkN b db.
Proof. reflexivity. Qed.
Lemma checkA_product n(A:Term nat n)B da db :
  checkA(Π A B)(AProduct da db)=checkN A da && checkN B db.
Proof. reflexivity. Qed.
Lemma checkA_application n(f u:Term nat n)df du :
  checkA(app f u)(AApplication df du)=checkA f df && checkN u du.
Proof. reflexivity. Qed.
Lemma checkW_beta n(A:Term nat n)b u da du :
  checkW(app(lam A b)u)(WBeta da du)=checkN A da && checkN u du.
Proof. reflexivity. Qed.
Lemma checkW_function n(f u:Term nat n)w :
  checkW(app f u)(WFunction w)=checkW f w.
Proof. reflexivity. Qed.
Lemma checkN_expansion n(t u:Term nat n)w d :
  witness_target t w=Some u ->
  checkN t(NExpand w d)=checkW t w && checkN u d.
Proof. intro H;cbn[checkN];now rewrite H. Qed.

Fixpoint checkN_sound d : forall n(t:Term nat n),
  checkN t d=true -> SN.SN t
with checkA_sound d : forall n(t:Term nat n),
  checkA t d=true -> SN.SNx t
with checkW_sound d : forall n(t:Term nat n),
  checkW t d=true -> exists u,
    witness_target t d=Some u /\ SN.WHR_SN t u.
Proof.
  - destruct d as[a|da db|w q];intros n t H.
    + apply SN.SN_SNx;exact(checkA_sound a n t H).
    + destruct t;try discriminate.
      apply andb_true_iff in H as[HA HB].
      apply SN.SN_λ;[exact(checkN_sound da _ _ HA)|exact(checkN_sound db _ _ HB)].
    + cbn[checkN]in H.
      destruct(witness_target t w)as[u|]eqn:HT;[|discriminate].
      apply andb_true_iff in H as[HW HN].
      destruct(checkW_sound w n t HW)as[v[HV HS]].
      rewrite HT in HV;inversion HV;subst v.
      eapply SN.SN_WHR;[exact HS|exact(checkN_sound q n u HN)].
  - destruct d as[| |da db|df du];intros n t H;destruct t;try discriminate.
    + apply SN.SNx_𝓤.
    + apply SN.SNx_var.
    + apply andb_true_iff in H as[HA HB].
      apply SN.SNx_Π;[exact(checkN_sound da _ _ HA)|exact(checkN_sound db _ _ HB)].
    + apply andb_true_iff in H as[HF HU].
      apply SN.SNx_app;[exact(checkA_sound df _ _ HF)|exact(checkN_sound du _ _ HU)].
  - destruct d as[da du|w];intros n t H;destruct t;try discriminate.
    + destruct t1;try discriminate.
      apply andb_true_iff in H as[HA HU].
      eexists;split;[reflexivity|].
      apply SN.WHR_SN_here;[exact(checkN_sound da _ _ HA)|exact(checkN_sound du _ _ HU)].
    + destruct(checkW_sound w _ _ H)as[v[HV HS]].
      exists(app v t2);split.
      * cbn[witness_target];now rewrite HV.
      * now apply SN.WHR_SN_there.
Defined.

(** Renaming does not modify certificate data. This is needed when a source
    substitution worker crosses a binder and lifts its replacement. *)
Lemma witness_target_rename w : forall n m (rho:Fin n->Fin m)(t:Term nat n),
  witness_target(rename rho t)w=option_map(rename rho)(witness_target t w).
Proof.
  induction w as[da du|w IH];intros n m rho t;destruct t;try reflexivity.
  - destruct t1;try reflexivity;cbn[witness_target rename].
    cbn[option_map];f_equal;symmetry;apply rename_subst.
  - cbn[witness_target rename];rewrite IH.
    destruct(witness_target t1 w);reflexivity.
Qed.

Theorem checks_rename :
  (forall d n m(rho:Fin n->Fin m)(t:Term nat n),
     checkN(rename rho t)d=checkN t d) /\
  (forall d n m(rho:Fin n->Fin m)(t:Term nat n),
     checkA(rename rho t)d=checkA t d) /\
  (forall d n m(rho:Fin n->Fin m)(t:Term nat n),
     checkW(rename rho t)d=checkW t d).
Proof.
  apply certificates_induction.
  - intros a IH n m rho t;cbn[checkN];apply IH.
  - intros da HA db HB n m rho t;destruct t;try reflexivity.
    cbn[checkN rename];now rewrite HA,HB.
  - intros w HW q HQ n m rho t;cbn[checkN];rewrite witness_target_rename.
    destruct(witness_target t w)as[u|];cbn[option_map];[now rewrite HW,HQ|reflexivity].
  - intros n m rho t;destruct t;reflexivity.
  - intros n m rho t;destruct t;reflexivity.
  - intros da HA db HB n m rho t;destruct t;try reflexivity.
    cbn[checkA rename];now rewrite HA,HB.
  - intros df HF du HU n m rho t;destruct t;try reflexivity.
    cbn[checkA rename];now rewrite HF,HU.
  - intros da HA du HU n m rho t;destruct t;try reflexivity.
    destruct t1;cbn[checkW rename];try reflexivity;now rewrite HA,HU.
  - intros w IH n m rho t;destruct t;try reflexivity.
    cbn[checkW rename];apply IH.
Qed.

End PositiveNormalizationCertificates.
Print Assumptions PositiveNormalizationCertificates.checkN_sound.
Print Assumptions PositiveNormalizationCertificates.checkA_sound.
Print Assumptions PositiveNormalizationCertificates.checkW_sound.
Print Assumptions PositiveNormalizationCertificates.witness_target_rename.
Print Assumptions PositiveNormalizationCertificates.checks_rename.
