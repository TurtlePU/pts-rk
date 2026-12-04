(** Quantitative bounds on the actual full-source compiler. Context lookup,
    classifier packets and explicit equality evidence are bounded together. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes ExplicitJudgments
  ExplicitRuleCodes ExplicitSourceSize ExplicitCertificateCompiler
  CertificateRenaming CertificateEqualityOperations CertificatePackets
  CertificateMass CertificatePacketMass CertificateEqualityMass ExplicitCompilerBudget.

Module ExplicitCompilerMass.
Import NativeProofCodes.NativeProofCodes ExplicitJudgments.ExplicitJudgments
  ExplicitRuleCodes.ExplicitRuleCodes ExplicitSourceSize.ExplicitSourceSize
  ExplicitCertificateCompiler.ExplicitCertificateCompiler
  CertificateRenaming.CertificateRenaming
  CertificateEqualityOperations.CertificateEqualityOperations
  CertificatePackets.CertificatePackets CertificateMass.CertificateMass
  CertificatePacketMass.CertificatePacketMass CertificateEqualityMass.CertificateEqualityMass
  ExplicitCompilerBudget.ExplicitCompilerBudget.

Definition packet_mass {n G t A} (p : @CertificateFor n G t A) := certificate_mass (raw p).
Definition context_bounded {n G} (H : @ContextPacket n G) B :=
  forall i, packet_mass (projT2 (H i)) <= B.
Definition typing_bounded {n G t A} (P : @TypedPacket n G t A) B :=
  packet_mass (term_certificate P) <= B /\ packet_mass (classifier_certificate P) <= B.
Definition equality_bounded {n G t u A} (P : @EqualityPacket n G t u A) B :=
  packet_mass (left_certificate P) <= B /\ packet_mass (right_certificate P) <= B /\
  packet_mass (equality_classifier P) <= B.
Definition typing_result_bounded {n G t A}
  (P : (@ContextPacket n G * TypedPacket G t A)%type) B :=
  context_bounded (fst P) B /\ typing_bounded (snd P) B.
Definition equality_result_bounded {n G t u A}
  (P : (@ContextPacket n G * EqualityPacket G t u A)%type) B :=
  context_bounded (fst P) B /\ equality_bounded (snd P) B.

Lemma context_bounded_mono n G (H : @ContextPacket n G) B C :
  context_bounded H B -> B <= C -> context_bounded H C.
Proof. intros HH HB i; eapply Nat.le_trans; [apply HH|exact HB]. Qed.
Lemma typing_result_mono n G t A (P : (@ContextPacket n G * TypedPacket G t A)%type) B C :
  typing_result_bounded P B -> B <= C -> typing_result_bounded P C.
Proof.
  intros [HC [HT HA]] H; split; [eapply context_bounded_mono; eassumption|split; lia].
Qed.
Lemma equality_result_mono n G t u A (P : (@ContextPacket n G * EqualityPacket G t u A)%type) B C :
  equality_result_bounded P B -> B <= C -> equality_result_bounded P C.
Proof.
  intros [HC [HT [HU HA]]] H; split; [eapply context_bounded_mono; eassumption|repeat split; lia].
Qed.

Lemma extension_mass n G A a (H : @ContextPacket n G) (p : CertificateFor G A (𝓤 a)) B :
  context_bounded H B -> packet_mass p <= B -> context_bounded (extend_context H p) B.
Proof.
  intros HH HP i; dependent elimination i as [fzero|fsucc j].
  - change (certificate_mass (rename_certificate (raw p) fsucc) <= B).
    rewrite certificate_rename_mass; exact HP.
  - specialize (HH j); cbn; destruct (H j) as [b q].
    change (certificate_mass (rename_certificate (raw q) fsucc) <= B).
    rewrite certificate_rename_mass; exact HH.
Qed.

Lemma substitution_equality_bound n (T : Term nat (S n)) (e : EqualityCode n) u v N B :
  1 <= N -> nodes T <= N -> nodes u <= N -> nodes v <= N ->
  witnessed e u v -> equality_mass e <= B+1 ->
  equality_mass (equal_substitution T e) <= (B+3)*(N*N+3)^N.
Proof.
  intros HN HT HU HV HE HB; unfold equal_substitution.
  eapply Nat.le_trans with (m:=(B+3)*(N*N+3)^(nodes T)).
  - apply replacements_mass with (s:=fin_match u (@var nat n)) (r:=fin_match v (@var nat n)); try lia.
    + intro i; dependent elimination i as [fzero|fsucc j]; cbn [fin_match];
        [exact HE|repeat split;reflexivity].
    + intro i; dependent elimination i as [fzero|fsucc j]; cbn [fin_match nodes]; lia.
    + intro i; dependent elimination i as [fzero|fsucc j]; cbn [fin_match nodes]; lia.
    + intro i; dependent elimination i as [fzero|fsucc j]; cbn [fin_match equality_mass nodes]; lia.
  - apply Nat.mul_le_mono_l, Nat.pow_le_mono_r; lia.
Qed.

Lemma compiled_equality_source n G t u A (d : @equal n G t u A) :
  equality_source (compile_equality d) = t.
Proof. exact (proj1 (proj2 (compile_equality_witnessed _ _ _ _ _ d))). Qed.
Lemma compiled_equality_target n G t u A (d : @equal n G t u A) :
  equality_target (compile_equality d) = u.
Proof. exact (proj2 (proj2 (compile_equality_witnessed _ _ _ _ _ d))). Qed.

Ltac source_arithmetic :=
  cbn [context_size typing_size equality_size] in *; unfold local_mass in *; lia.
Ltac promote_children N h M :=
  repeat match goal with IH : forall k, _ -> _ |- _ =>
    specialize (IH N ltac:(source_arithmetic));
    let HM := fresh "HM" in
    match type of IH with
    | context_bounded ?P (budget N ?s) =>
      assert (HM : context_bounded P M) by
        (eapply context_bounded_mono; [exact IH|unfold M; apply budget_monotone; unfold h; source_arithmetic]);
      clear IH
    | typing_result_bounded ?P (budget N ?s) =>
      assert (HM : typing_result_bounded P M) by
        (eapply typing_result_mono; [exact IH|unfold M; apply budget_monotone; unfold h; source_arithmetic]);
      clear IH
    | equality_result_bounded ?P (budget N ?s) /\ ?v <= budget N ?s =>
      destruct IH as [IH IV];
      assert (HM : equality_result_bounded P M /\ v <= M) by
        (assert (HL : budget N s <= M) by
          (unfold M; apply budget_monotone; unfold h; source_arithmetic);
         split; [eapply equality_result_mono; eassumption|lia]);
      clear IH IV; destruct HM
    end
  end.
Ltac unpack_children :=
  repeat match goal with
  | IH : typing_result_bounded (compile_typing ?d) _ |- _ =>
    let C := fresh "C" in let P := fresh "P" in
    destruct (compile_typing d) as [C P];
    cbn [typing_result_bounded typing_bounded fst snd] in IH; destruct IH as [? [? ?]]
  | IH : equality_result_bounded (compile_equal ?d) _ |- _ =>
    let C := fresh "C" in let P := fresh "P" in
    destruct (compile_equal d) as [C P];
    cbn [equality_result_bounded equality_bounded fst snd] in IH; destruct IH as [? [? [? ?]]]
  end.

Ltac endpoint_nodes :=
  cbn [equality_source equality_target];
  rewrite ?compiled_equality_source, ?compiled_equality_target; lia.

Lemma substitution_polynomial x p q g u :
  2 <= x -> p <= x -> q <= x -> g <= x -> u <= x ->
  p*(q+g+3+(S u)*p) <= 4*x^3.
Proof.
  intros HX HP HQ HG HU.
  eapply Nat.le_trans with (m:=x*(x+x+3+(x+1)*x)).
  - apply Nat.mul_le_mono; [exact HP|].
    pose proof (Nat.mul_le_mono (u+1) (x+1) p x ltac:(lia) HP); lia.
  - cbn [Nat.pow]; nia.
Qed.
Lemma binder_polynomial x p g a b q e :
  2 <= x -> p <= x -> g <= x -> a <= x -> b <= x -> q <= x -> e <= x ->
  p*(g+3*a+3*b+q+e+12+p) <= 16*x^2.
Proof.
  intros; eapply Nat.le_trans with (m:=x*(10*x+12)).
  - apply Nat.mul_le_mono; lia.
  - cbn [Nat.pow]; nia.
Qed.
Lemma congruence_polynomial x N e f :
  2 <= x -> N <= x -> e <= x+1 -> f <= x+1 ->
  1+(N+2)*(e+f) <= 10*x^2.
Proof.
  intros; eapply Nat.le_trans with (m:=1+(x+2)*(2*x+2)).
  - apply Nat.add_le_mono_l, Nat.mul_le_mono; lia.
  - cbn [Nat.pow]; nia.
Qed.
Ltac copied_bounds N M :=
  try match goal with |- context [certificate_mass (raw (substitution_certificate ?p ?q))] =>
    pose proof (substitution_packet_mass _ _ _ _ _ _ p q) as HSUB
  end;
  try match goal with |- context [certificate_mass (raw (binder_certificate ?p ?e ?HE ?q))] =>
    pose proof (binder_packet_mass _ _ _ _ _ _ _ p e HE q) as HBIND
  end;
  try match goal with |- context [equality_mass (eq_product ?e ?f)] =>
    pose proof (product_mass _ e f N ltac:(endpoint_nodes) ltac:(endpoint_nodes)) as HCONG
  end;
  try match goal with |- context [equality_mass (eq_lambda ?e ?f)] =>
    pose proof (lambda_mass _ e f N ltac:(endpoint_nodes) ltac:(endpoint_nodes)) as HCONG
  end;
  try match goal with |- context [equality_mass (eq_application ?e ?f)] =>
    pose proof (application_mass _ e f N ltac:(endpoint_nodes) ltac:(endpoint_nodes)) as HCONG
  end;
  try match goal with |- context [equality_mass (equal_substitution ?T (Symmetry (compile_equality ?d)))] =>
    match type of d with @equal ?n ?G ?u ?v ?A =>
      pose proof (substitution_equality_bound n T (Symmetry (compile_equality d)) v u N M
        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
        ltac:(apply symmetry_witnessed, compile_equality_witnessed)
        ltac:(cbn [equality_mass];lia)) as HESUB
    end
  end;
  repeat match goal with |- context [nodes (subst ?T ?u)] =>
    let HX := fresh "Hsubnodes" in pose proof (nodes_subst T u) as HX;
    let x := fresh "subnodes" in remember (nodes (subst T u)) as x in *
  end;
  cbn [equality_mass nodes] in *.

Theorem compiler_mass :
  (forall n G (d : @wf n G) N, context_size d <= N ->
    context_bounded (compile_context d) (budget N (context_size d))) /\
  (forall n G t A (d : @typ n G t A) N, typing_size d <= N ->
    typing_result_bounded (compile_typing d) (budget N (typing_size d))) /\
  (forall n G t u A (d : @equal n G t u A) N, equality_size d <= N ->
    equality_result_bounded (compile_equal d) (budget N (equality_size d)) /\
    equality_mass (compile_equality d) <= budget N (equality_size d)).
Proof.
  apply certificate_induction; intros.
  all: match goal with HN : ?s <= ?N |- _ =>
    set (h := Nat.pred s);
    assert (HS : s = S h) by (unfold h; source_arithmetic);
    rewrite HS; cbn [budget]; set (M := budget N h);
    pose proof (budget_seed N h) as HMseed; fold M in HMseed;
    promote_children N h M; clearbody M; clearbody h; clear HS
  end.
  all: cbn [compile_context compile_typing compile_equal]; unpack_children.
  all: try match goal with H : context_bounded (compile_context ?w) _
      |- context [compile_context ?w ?i] =>
    pose proof (H i) as Hlookup; destruct (compile_context w i) as [a0 p]
  end.
  all: try solve [unfold context_bounded; intro i; inversion i].
  all: try solve [eapply context_bounded_mono; [eapply extension_mass; eassumption|apply step_budget_self]].
  all: try match goal with |- context [product_parts ?p] =>
    pose proof (product_parts_mass _ _ _ _ _ p) as HP;
    destruct (product_parts p) as [a0 [b0 [pA pB]]]; cbn [projT2 fst snd] in HP
  end.
  all: cbn [typing_result_bounded equality_result_bounded typing_bounded equality_bounded
    fst snd term_certificate classifier_certificate left_certificate right_certificate equality_classifier].
  all: repeat split.
  all: try solve [eapply context_bounded_mono; [eassumption|apply step_budget_self]].
  all: unfold packet_mass in *.
  all: cbn [fst snd term_certificate classifier_certificate left_certificate right_certificate equality_classifier
    sort_certificate variable_certificate product_certificate lambda_certificate
    application_certificate conversion_certificate raw certificate_mass compile_equality equality_mass step_mass nodes].
  all: cbn [context_size typing_size equality_size] in *; unfold local_mass in *;
    cbn [judgment_mass instance_mass conclusion context_mass nodes projT2 fst snd] in *.
  all: pose proof (polynomial_budget N M) as HB;
    pose proof (self_power (M+N+2) 4 ltac:(lia) ltac:(lia)) as HX;
    assert (HL : 100*(M+N+2) <= step_budget N M) by nia; clear HB HX.
  all: unfold Rank.RankEstimate.Syn in *; try lia.
  all: try solve [eapply Nat.le_trans; [eassumption|apply step_budget_self]].
  all: try solve [eapply Nat.le_trans; [|exact HL]; clear HL; lia].
  all: copied_bounds N M.
  all: cbn [subst replace fst snd projT1 projT2] in *.
  all: pose proof (exponential_budget N M) as HB;
    set (X:=M+N+2) in *;
    assert (HXM : M <= X) by (unfold X;lia);
    assert (HXN : N <= X) by (unfold X;lia);
    assert (HX : 2 <= X) by (unfold X;lia); clearbody X.
  all: try match type of HSUB with ?v <= _ =>
    assert (HSUBsmall : v <= 4*X^3) by
      (eapply Nat.le_trans; [exact HSUB|apply substitution_polynomial];
       first [lia|eapply Nat.le_trans; [eassumption|exact HXM]|
         eapply Nat.le_trans; [apply Nat.le_add_l|];
         eapply Nat.le_trans; [exact HP|];
         eapply Nat.le_trans; [eassumption|exact HXM]]); clear HSUB
  end.
  all: try match type of HBIND with ?v <= _ =>
    assert (HBINDsmall : v <= 16*X^2) by
      (eapply Nat.le_trans; [exact HBIND|apply binder_polynomial;lia]); clear HBIND
  end.
  all: try match type of HCONG with ?v <= _ =>
    assert (HCONGsmall : v <= 10*X^2) by
      (eapply Nat.le_trans; [exact HCONG|apply congruence_polynomial;lia]); clear HCONG
  end.
  all: try match goal with H : ?v <= nodes ?T * nodes ?u |- _ =>
    assert (HnodesSmall : v <= X^2) by
      (eapply Nat.le_trans; [exact H|rewrite Nat.pow_2_r;apply Nat.mul_le_mono;lia])
  end.
  all: pose proof (self_power X 3 ltac:(lia) ltac:(lia)) as HX3;
    assert (H23 : X^2 <= X^3) by (apply Nat.pow_le_mono_r;lia);
    assert (H34 : X^3 <= X^4) by (apply Nat.pow_le_mono_r;lia).
  all: cbn [subst replace fst snd projT1 projT2] in *.
  all: try solve [eapply Nat.le_trans; [|exact HB]; clear HB HL; lia].
  all: try solve [eapply Nat.le_trans; [exact HSUBsmall|];
    eapply Nat.le_trans; [|exact HB]; lia].
  assert (HrightNodes : subnodes <= X^2).
  { eapply Nat.le_trans; [exact Hsubnodes|rewrite Nat.pow_2_r;apply Nat.mul_le_mono;lia]. }
  eapply Nat.le_trans.
  - apply Nat.add_le_mono; [apply Nat.add_le_mono; [apply Nat.le_refl|exact HSUBsmall]|exact HESUB].
  - eapply Nat.le_trans; [|exact HB]; lia.
Qed.

Theorem compiled_data_tower n G t A (d : @typ n G t A) N :
  typing_size d <= N -> certificate_mass (compile d) <= tower (3*N) (N+32).
Proof.
  intro HN.
  destruct (proj1 (proj2 compiler_mass) _ _ _ _ d N HN) as [_ [HT HA]].
  eapply Nat.le_trans; [exact HT|].
  eapply Nat.le_trans; [apply budget_monotone; exact HN|apply budget_tower].
Qed.

End ExplicitCompilerMass.
Print Assumptions ExplicitCompilerMass.substitution_equality_bound.
Print Assumptions ExplicitCompilerMass.compiler_mass.
Print Assumptions ExplicitCompilerMass.compiled_data_tower.
