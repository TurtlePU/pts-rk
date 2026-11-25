(** Instrumented equality congruence. Its constructor callbacks have unit
    cost. Each operand's endpoints are computed once and reused. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateMass
  CertificateEqualityOperations CertificateTraversalCost CertificateEndpointCost.

Module CertificateCongruenceCost.
Import NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass
  CertificateEqualityOperations.CertificateEqualityOperations
  CertificateTraversalCost.CertificateTraversalCost CertificateEndpointCost.CertificateEndpointCost.

Fixpoint lift_equality_run {n m} (F:Term nat n->Term nat m*nat)
    (S:StepCode n->StepCode m*nat) (e:EqualityCode n) : EqualityCode m*nat :=
  match e with
  | Refl t => build1 Refl (F t)
  | Reduce p => build1 Reduce (S p)
  | Symmetry e => build1 Symmetry (lift_equality_run F S e)
  | Transitivity e f => build2 Transitivity (lift_equality_run F S e) (lift_equality_run F S f)
  end.
Theorem lift_equality_value n (e:EqualityCode n) m F S f s :
  (forall t,fst(F t)=f t) -> (forall p,fst(S p)=s p) ->
  fst(@lift_equality_run n m F S e)=lift_equality f s e.
Proof.
  intros HF HS;induction e;cbn [lift_equality_run lift_equality build1 build2 fst];
    rewrite ?HF,?HS,?IHe,?IHe1,?IHe2;reflexivity.
Qed.
Theorem lift_equality_work n (e:EqualityCode n) m F S K :
  (forall t,snd(F t)<=K) -> (forall p,snd(S p)<=K) ->
  snd(@lift_equality_run n m F S e)<=(K+1)*equality_mass e.
Proof.
  intros HF HS;induction e;cbn [lift_equality_run equality_mass build1 build2 snd];
    try match goal with |- context [snd(F ?t)] =>pose proof(HF t) end;
    try match goal with |- context [snd(S ?p)] =>pose proof(HS p) end;nia.
Qed.

Definition combine_code {n m k}
    (T:Term nat n->Term nat m->Term nat k)
    (L:StepCode n->Term nat m->StepCode k)
    (R:Term nat n->StepCode m->StepCode k) (e:EqualityCode n) (f:EqualityCode m) :=
  Transitivity
    (lift_equality (fun t=>T t (equality_source f)) (fun p=>L p (equality_source f)) e)
    (lift_equality (T (equality_target e)) (R (equality_target e)) f).

(** The only executable instances below use original term/step constructors
    for T,L,R. This helper does not assign unit cost to arbitrary operations. *)
Definition combine_run {n m k}
    (T:Term nat n->Term nat m->Term nat k)
    (L:StepCode n->Term nat m->StepCode k)
    (R:Term nat n->StepCode m->StepCode k) (e:EqualityCode n) (f:EqualityCode m) :=
  let er:=equality_endpoints_run e in let fr:=equality_endpoints_run f in
  let left:=lift_equality_run (fun t=>(T t (fst(fst fr)),1)) (fun p=>(L p (fst(fst fr)),1)) e in
  let right:=lift_equality_run (fun t=>(T (snd(fst er)) t,1)) (fun p=>(R (snd(fst er)) p,1)) f in
  (Transitivity(fst left)(fst right),3+snd er+snd fr+snd left+snd right).

Theorem combine_value n m k T L R e f :
  fst(@combine_run n m k T L R e f)=combine_code T L R e f.
Proof.
  unfold combine_run,combine_code;cbn [fst].
  rewrite !equality_endpoints_value;cbn [fst snd].
  f_equal;apply lift_equality_value;intro;reflexivity.
Qed.

Theorem combine_work n m k T L R e f M : equality_mass e+equality_mass f<=M ->
  snd(@combine_run n m k T L R e f)<=32*(M+1)^5.
Proof.
  intro HM;pose proof(equality_endpoints_work _ e M ltac:(lia))as HE;
    pose proof(equality_endpoints_work _ f M ltac:(lia))as HF.
  unfold combine_run;cbn [snd].
  repeat match goal with |- context [@snd ?Ty nat (@lift_equality_run ?n ?m ?F ?S ?e)] =>
    let z:=fresh "z" in let E:=fresh "E" in let H:=fresh "HL" in
    remember (@snd Ty nat (@lift_equality_run n m F S e)) as z eqn:E;
    assert (H:z<=2*equality_mass e) by
      (subst z;apply lift_equality_work with(K:=1);intro;reflexivity)
  end.
  assert (HP : 1<=(M+1)^4) by (change(1^4<=(M+1)^4);apply Nat.pow_le_mono_l;lia).
  rewrite (Nat.pow_succ_r' (M+1) 4);nia.
Qed.

Definition product_run {n} (e:EqualityCode n) f :=combine_run (fun A B=>Π A B) PiLeft PiRight e f.
Definition lambda_run {n} (e:EqualityCode n) f :=combine_run (@lam nat n) LamLeft LamRight e f.
Definition application_run {n} (e f:EqualityCode n) :=combine_run (@app nat n) AppLeft AppRight e f.
Theorem product_value n (e:EqualityCode n) f : fst(product_run e f)=eq_product e f.
Proof. apply combine_value. Qed.
Theorem lambda_value n (e:EqualityCode n) f : fst(lambda_run e f)=eq_lambda e f.
Proof. apply combine_value. Qed.
Theorem application_value n (e f:EqualityCode n) : fst(application_run e f)=eq_application e f.
Proof. apply combine_value. Qed.

Lemma lift_mass_lower n (e:EqualityCode n) m F S :
  (forall t,nodes t<=nodes(F t)) -> (forall p,step_mass p<=step_mass(S p)) ->
  equality_mass e<=equality_mass(@lift_equality n m F S e).
Proof.
  intros HF HS;induction e;cbn [lift_equality equality_mass];
    try match goal with |- context [nodes(F ?t)]=>pose proof(HF t) end;
    try match goal with |- context [step_mass(S ?p)]=>pose proof(HS p) end;lia.
Qed.
Lemma product_mass_lower n (e:EqualityCode n) f :
  1+equality_mass e+equality_mass f<=equality_mass(eq_product e f).
Proof.
  unfold eq_product;cbn [equality_mass];apply le_n_S,Nat.add_le_mono;
    apply lift_mass_lower;
    intro;cbn [nodes step_mass];lia.
Qed.
Lemma lambda_mass_lower n (e:EqualityCode n) f :
  1+equality_mass e+equality_mass f<=equality_mass(eq_lambda e f).
Proof.
  unfold eq_lambda;cbn [equality_mass];apply le_n_S,Nat.add_le_mono;
    apply lift_mass_lower;
    intro;cbn [nodes step_mass];lia.
Qed.
Lemma application_mass_lower n (e f:EqualityCode n) :
  1+equality_mass e+equality_mass f<=equality_mass(eq_application e f).
Proof.
  unfold eq_application;cbn [equality_mass];apply le_n_S,Nat.add_le_mono;
    apply lift_mass_lower;
    intro;cbn [nodes step_mass];lia.
Qed.

End CertificateCongruenceCost.
Print Assumptions CertificateCongruenceCost.combine_value.
Print Assumptions CertificateCongruenceCost.combine_work.
Print Assumptions CertificateCongruenceCost.product_mass_lower.
