(** Executable equality substitution, using the costed congruences and
    charging every lifted equality callback. Its work is bounded by the
    input term and actual output mass, whose separate bound is already proved. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateMass
  CertificateRenaming CertificateEqualityOperations CertificateTraversalCost CertificateCongruenceCost.

Module CertificateEqualityCost.
Import NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass
  CertificateRenaming.CertificateRenaming CertificateEqualityOperations.CertificateEqualityOperations
  CertificateTraversalCost.CertificateTraversalCost CertificateCongruenceCost.CertificateCongruenceCost.

Definition compose_run {A B C} (f:A->B->C*nat) (x:A*nat) (y:B*nat) :=
  let r:=f(fst x)(fst y) in (fst r,1+snd x+snd y+snd r).
Definition lift_equalities_run {n m} (es:Fin n->EqualityCode m*nat) (i:Fin(S n)) :=
  fin_match (Refl(var fzero),1)
    (fun j=>let er:=es j in let rr:=rename_equality_run(fst er)(fun k=>(fsucc k,1)) in
      (fst rr,1+snd er+snd rr)) i.
Fixpoint equal_replacements_run {n} (t:Term nat n) {m} (es:Fin n->EqualityCode m*nat) : EqualityCode m*nat :=
  match t with
  | 𝓤 a => (Refl(𝓤 a),2)
  | var i => let r:=es i in (fst r,S(snd r))
  | Π A B => compose_run product_run (equal_replacements_run A es)
      (equal_replacements_run B (lift_equalities_run es))
  | lam A b => compose_run lambda_run (equal_replacements_run A es)
      (equal_replacements_run b (lift_equalities_run es))
  | app f u => compose_run application_run (equal_replacements_run f es) (equal_replacements_run u es)
  end.

Lemma lift_equalities_value n m es rs : (forall i,fst(es i)=rs i) ->
  forall i,fst(@lift_equalities_run n m es i)=lift_equalities rs i.
Proof.
  intros H i;dependent elimination i as [fzero|fsucc j];[reflexivity|].
  change (fst(rename_equality_run(fst(es j))(fun k=>(fsucc k,1)))=rename_equality(rs j)fsucc).
  rewrite (rename_equality_value m (fst(es j)) (S m) (fun k=>(fsucc k,1)) fsucc (fun _=>eq_refl)),H;reflexivity.
Qed.
Theorem equal_replacements_value n (t:Term nat n) : forall m es rs,
  (forall i,fst(es i)=rs i) -> fst(@equal_replacements_run n t m es)=equal_replacements t rs.
Proof.
  induction t;intros m es rs H;cbn [equal_replacements_run equal_replacements compose_run fst];
    rewrite ?product_value,?lambda_value,?application_value;
    try apply H;f_equal;eauto using lift_equalities_value.
Qed.

Definition equality_environment {n m} (es:Fin n->EqualityCode m*nat) V Q :=
  forall i,equality_mass(fst(es i))<=V /\ snd(es i)<=Q.
Definition equality_lift_charge V := 2+8*(1+V)*V.
Lemma lift_equalities_environment n m es V Q : 2<=V -> equality_environment es V Q ->
  equality_environment (@lift_equalities_run n m es) V (Q+equality_lift_charge V).
Proof.
  intros HV H i;dependent elimination i as [fzero|fsucc j].
  - cbn [lift_equalities_run fin_match equality_mass nodes fst snd];unfold equality_lift_charge;lia.
  - change (equality_mass(fst(rename_equality_run(fst(es j))(fun k=>(fsucc k,1))))<=V /\
      1+snd(es j)+snd(rename_equality_run(fst(es j))(fun k=>(fsucc k,1)))<=Q+equality_lift_charge V).
    destruct(H j)as[HM HW];split.
    + rewrite (rename_equality_value m (fst(es j)) (S m) (fun k=>(fsucc k,1)) fsucc (fun _=>eq_refl)),
        equality_rename_mass;exact HM.
    + pose proof(rename_equality_work m (fst(es j)) (S m) (fun k=>(fsucc k,1))
        1 (1+V) (fun _=>Nat.le_refl 1) ltac:(lia))as HR.
      assert (HR' : snd(rename_equality_run(fst(es j))(fun k=>(fsucc k,1)))<=8*(1+V)*V).
      { eapply Nat.le_trans;[exact HR|apply Nat.mul_le_mono_l;exact HM]. }
      unfold equality_lift_charge;lia.
Qed.

Theorem equal_replacements_reserve n (t:Term nat n) : forall m es V Q B M,
  2<=V -> equality_environment es V Q -> Q+nodes t*equality_lift_charge V<=B ->
  equality_mass(fst(@equal_replacements_run n t m es))<=M ->
  snd(equal_replacements_run t es)<=(B+32*(M+1)^5+4)*nodes t.
Proof.
  induction t;intros m es V Q B M HV HE HB HM;cbn [nodes] in HB|-*.
  all: cbn [equal_replacements_run compose_run fst] in HM;
    rewrite ?product_value,?lambda_value,?application_value in HM.
  all: try match type of HM with context [eq_product ?e ?f]=>pose proof(product_mass_lower _ e f)as HL end.
  all: try match type of HM with context [eq_lambda ?e ?f]=>pose proof(lambda_mass_lower _ e f)as HL end.
  all: try match type of HM with context [eq_application ?e ?f]=>pose proof(application_mass_lower _ e f)as HL end.
  all: try specialize (IHt1 m es V Q B M HV HE ltac:(nia) ltac:(lia)).
  all: try specialize (IHt2 m es V Q B M HV HE ltac:(nia) ltac:(lia)).
  all: try specialize (IHt2 (S m) (lift_equalities_run es) V (Q+equality_lift_charge V) B M HV
    (lift_equalities_environment _ _ es V Q HV HE) ltac:(nia) ltac:(lia)).
  all: cbn [equal_replacements_run compose_run snd].
  all: repeat match goal with
    | |- context [snd(product_run ?e ?f)] =>
      let z:=fresh "z" in let E:=fresh "E" in let H:=fresh "HC" in
      remember(snd(product_run e f))as z eqn:E;
      assert(H:z<=32*(M+1)^5)by(subst z;apply combine_work;lia)
    | |- context [snd(lambda_run ?e ?f)] =>
      let z:=fresh "z" in let E:=fresh "E" in let H:=fresh "HC" in
      remember(snd(lambda_run e f))as z eqn:E;
      assert(H:z<=32*(M+1)^5)by(subst z;apply combine_work;lia)
    | |- context [snd(application_run ?e ?f)] =>
      let z:=fresh "z" in let E:=fresh "E" in let H:=fresh "HC" in
      remember(snd(application_run e f))as z eqn:E;
      assert(H:z<=32*(M+1)^5)by(subst z;apply combine_work;lia)
  end.
  all: try match goal with H : equality_environment ?r _ _ |- context [snd(?r ?i)] =>pose proof(H i)as[HP HQ]end.
  all: assert(HQB:Q<=B)by lia;clear HV HE HB HM.
  all: nia.
Qed.

Theorem equal_replacements_work n (t:Term nat n) m es V Q M :
  2<=V -> equality_environment es V Q ->
  equality_mass(fst(@equal_replacements_run n t m es))<=M ->
  snd(equal_replacements_run t es)<=
    (Q+nodes t*equality_lift_charge V+32*(M+1)^5+4)*nodes t.
Proof. intros HV HE HM;eapply equal_replacements_reserve;try eassumption;reflexivity. Qed.

Definition equal_substitution_run {n} (t:Term nat(S n)) (e:EqualityCode n) :=
  equal_replacements_run t (fin_match (e,1) (fun i=>(Refl(var i),2))).
Theorem equal_substitution_value n (t:Term nat(S n)) e :
  fst(equal_substitution_run t e)=equal_substitution t e.
Proof.
  apply equal_replacements_value;intro i;dependent elimination i;reflexivity.
Qed.

End CertificateEqualityCost.
Print Assumptions CertificateEqualityCost.equal_replacements_value.
Print Assumptions CertificateEqualityCost.equal_replacements_work.
Print Assumptions CertificateEqualityCost.equal_substitution_value.
