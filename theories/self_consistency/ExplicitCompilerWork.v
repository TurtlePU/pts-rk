(** Work of the full compiler in the documented constructor/word model.
    Data bounds are obtained from the independent mass proof and exact
    erasure; work is accumulated from the instrumented operations. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes ExplicitJudgments ExplicitRuleCodes
  ExplicitSourceSize ExplicitCertificateCompiler CertificatePackets CertificateEqualityOperations
  CertificateMass CertificatePacketMass ExplicitCompilerBudget ExplicitCompilerMass
  CertificateTraversalCost CertificateCongruenceCost CertificateEqualityCost CertificateLookupCost
  CertificatePacketCost CertificateProductCost CertificateWorkEnvelope
  ExplicitCompilerExecution ExplicitCompilerErasure.

Module ExplicitCompilerWork.
Import NativeProofCodes.NativeProofCodes ExplicitJudgments.ExplicitJudgments ExplicitRuleCodes.ExplicitRuleCodes
  ExplicitSourceSize.ExplicitSourceSize ExplicitCertificateCompiler.ExplicitCertificateCompiler
  CertificatePackets.CertificatePackets CertificateEqualityOperations.CertificateEqualityOperations
  CertificateMass.CertificateMass CertificatePacketMass.CertificatePacketMass
  ExplicitCompilerBudget.ExplicitCompilerBudget ExplicitCompilerMass.ExplicitCompilerMass
  CertificateTraversalCost.CertificateTraversalCost CertificateEqualityCost.CertificateEqualityCost
  CertificateLookupCost.CertificateLookupCost CertificatePacketCost.CertificatePacketCost
  CertificateProductCost.CertificateProductCost CertificateWorkEnvelope.CertificateWorkEnvelope
  ExplicitCompilerExecution.ExplicitCompilerExecution ExplicitCompilerErasure.ExplicitCompilerErasure.

Definition work_budget M h:=(worker_work(S M)+32)*16^h.
Lemma work_seed M h:worker_work(S M)+32<=work_budget M h.
Proof. unfold work_budget;pose proof(power_at_least_one 16 h ltac:(lia));nia. Qed.
Lemma work_step M h:work_budget M(S h)=16*work_budget M h.
Proof. unfold work_budget;rewrite Nat.pow_succ_r';nia. Qed.
Lemma work_mono M i j:i<=j->work_budget M i<=work_budget M j.
Proof. intro H;unfold work_budget;apply Nat.mul_le_mono_l,Nat.pow_le_mono_r;lia. Qed.

Definition context_data_mass {n}(H:ContextData n)M:=forall i,certificate_mass(snd(fst(H i)))<=M.
Definition typing_data_mass {n}(P:ContextData n*TypingData n)M:=
  context_data_mass(fst P)M /\ certificate_mass(data_term(snd P))<=M /\ certificate_mass(data_classifier(snd P))<=M.
Definition equality_data_mass {n}(P:ContextData n*EqualityData n)M:=
  context_data_mass(fst P)M /\ certificate_mass(data_left(snd P))<=M /\
  certificate_mass(data_right(snd P))<=M /\ certificate_mass(data_equality_classifier(snd P))<=M.

Lemma context_capacity n G(d:@wf n G) N:context_size d<=N ->
  context_data_mass(fst(context_run d))(budget N N).
Proof.
  intros HN i;pose proof(proj1 compiler_mass _ _ d N HN i)as HM.
  rewrite(proj1 compiler_erasure _ _ d i);cbn [snd].
  eapply Nat.le_trans;[exact HM|apply budget_monotone;exact HN].
Qed.
Lemma typing_capacity n G t A(d:@typ n G t A) N:typing_size d<=N ->
  typing_data_mass(fst(typing_run d))(budget N N).
Proof.
  intro HN;pose proof(proj1(proj2 compiler_mass) _ _ _ _ d N HN)as HM.
  pose proof(proj1(proj2 compiler_erasure) _ _ _ _ d)as HE.
  destruct(compile_typing d)as[C P];destruct(typing_run d)as[[D Q]cost].
  destruct HE as[HE HQ];cbn [fst snd] in HQ;subst Q;cbn [fst snd] in *.
  destruct HM as[HC[HT HA]];unfold typing_data_mass;cbn [typing_view data_term data_classifier fst snd].
  unfold packet_mass in *;cbn [fst snd] in *;pose proof(budget_monotone N (typing_size d) N HN)as HB;repeat split;try lia.
  intro i;rewrite(HE i);cbn [snd];eapply Nat.le_trans;[apply HC|exact HB].
Qed.
Lemma equality_capacity n G t u A(d:@equal n G t u A) N:equality_size d<=N ->
  equality_data_mass(fst(equality_run d))(budget N N) /\ equality_mass(compile_equality d)<=budget N N.
Proof.
  intro HN;pose proof(proj2(proj2 compiler_mass) _ _ _ _ _ d N HN)as[HM HB].
  pose proof(proj2(proj2 compiler_erasure) _ _ _ _ _ d)as HE.
  destruct(compile_equal d)as[C P];destruct(equality_run d)as[[D Q]cost].
  destruct HE as[HE HQ];cbn [fst snd] in HQ;subst Q;cbn [fst snd] in *.
  destruct HM as[HC[HT[HU HA]]];unfold equality_data_mass;cbn [equality_view data_left data_right data_equality_classifier fst snd].
  unfold packet_mass in *;cbn [fst snd] in *;pose proof(budget_monotone N (equality_size d) N HN)as HBN;repeat split;try lia.
  intro i;rewrite(HE i);cbn [snd];eapply Nat.le_trans;[apply HC|exact HBN].
Qed.
Lemma evidence_capacity n G t u A(d:@equal n G t u A) N:equality_size d<=N ->
  equality_mass(fst(evidence_run d))<=budget N N.
Proof. intro HN;rewrite evidence_value;exact(proj2(equality_capacity _ _ _ _ _ d N HN)). Qed.

Lemma product_data_mass n(p:Certificate n) parts:fst(product_run p)=Some parts ->
  certificate_mass(domain_certificate parts)+certificate_mass(codomain_certificate parts)<=certificate_mass p.
Proof.
  revert parts;induction p;intros parts H;cbn [product_run fst] in H;try discriminate.
  - injection H as H;subst parts;cbn [domain_certificate codomain_certificate certificate_mass];lia.
  - specialize(IHp1 parts H);cbn [certificate_mass];lia.
Qed.

Theorem evidence_work n G t u A(d:@equal n G t u A):forall N,equality_size d<=N ->
  snd(evidence_run d)<=work_budget(budget N N)(equality_size d).
Proof.
  induction d;intros N HN.
  all: match type of HN with ?s <= ?bound =>set(h:=Nat.pred s);
    assert(HS:s=S h)by(unfold h;cbn [equality_size];unfold local_mass;lia)end.
  all: rewrite HS,work_step;set(M:=budget N N);set(C:=work_budget M h).
  all: pose proof(work_seed M h)as HSeed;fold C in HSeed.
  all: repeat match goal with IH:forall N,_->_|-_=>
    let HB:=fresh "HB" in let HM:=fresh "HM" in
    match type of IH with forall N,equality_size ?d<=N->_=>
      assert(HB:equality_size d<=N)by(cbn [equality_size] in HN;unfold local_mass in *;lia);
      pose proof(evidence_capacity _ _ _ _ _ d N HB)as HM;fold M in HM;
      specialize(IH N HB);
      let HC:=fresh "HC" in assert(HC:snd(evidence_run d)<=C)by
        (eapply Nat.le_trans;[exact IH|apply work_mono;unfold h;cbn [equality_size];unfold local_mass;lia]);
      clear IH
    end
  end.
  all: cbn [evidence_run build1 build2 compose_run fst snd].
  all: try solve[lia].
  all: match goal with |- context[snd(CertificateCongruenceCost.product_run ?e ?f)]=>
    assert(Hlocal:snd(CertificateCongruenceCost.product_run e f)<=worker_work(S M))by
      (apply congruence_envelope;lia)
  | |- context[snd(CertificateCongruenceCost.lambda_run ?e ?f)]=>
    assert(Hlocal:snd(CertificateCongruenceCost.lambda_run e f)<=worker_work(S M))by
      (apply congruence_envelope;lia)
  | |- context[snd(CertificateCongruenceCost.application_run ?e ?f)]=>
    assert(Hlocal:snd(CertificateCongruenceCost.application_run e f)<=worker_work(S M))by
      (apply congruence_envelope;lia)
  end.
  all: lia.
Qed.

Definition context_cost {n}(H:ContextData n)c C:=c<=C /\ forall i,snd(H i)<=C.
Definition typing_cost {n}(r:(ContextData n*TypingData n)*nat)C:=context_cost(fst(fst r))(snd r)C.
Definition equality_cost {n}(r:(ContextData n*EqualityData n)*nat)C:=context_cost(fst(fst r))(snd r)C.
Lemma context_cost_mono n(H:ContextData n)c C D:context_cost H c C->C<=D->context_cost H c D.
Proof. intros[HC HQ]HD;split;[lia|intro i;pose proof(HQ i);lia]. Qed.

Lemma extension_work n(H:ContextData n)a p M C:
  context_data_mass H M->certificate_mass p<=M->(forall i,snd(H i)<=C)->
  forall i,snd(extend_data H a p i)<=1+C+worker_work(S M).
Proof.
  intros HM HP HQ i;dependent elimination i as[fzero|fsucc j].
  - change(1+snd(rename_certificate_run p(fun k=>(fsucc k,1)))<=1+C+worker_work(S M)).
    pose proof(rename_envelope _ p (S M) ltac:(lia));lia.
  - change(1+snd(H j)+snd(rename_certificate_run(snd(fst(H j)))(fun k=>(fsucc k,1)))<=1+C+worker_work(S M)).
    pose proof(rename_envelope _ (snd(fst(H j))) (S M) ltac:(pose proof(HM j);lia));pose proof(HQ j);lia.
Qed.

Ltac child_work N M h C:=
  repeat match goal with IH:forall N,_->_|-_=>
    let HB:=fresh "HB" in let HM:=fresh "HM" in let HC:=fresh "HC" in
    match type of IH with
    | forall N,context_size ?d<=N->_=>
      assert(HB:context_size d<=N)by(source_arithmetic);
      pose proof(context_capacity _ _ d N HB)as HM;fold M in HM;
      specialize(IH N HB);
      assert(HC:context_cost(fst(context_run d))(snd(context_run d))C)by
        (eapply context_cost_mono;[exact IH|apply work_mono;unfold h;source_arithmetic]);clear IH
    | forall N,typing_size ?d<=N->_=>
      assert(HB:typing_size d<=N)by(source_arithmetic);
      pose proof(typing_capacity _ _ _ _ d N HB)as HM;fold M in HM;
      specialize(IH N HB);
      assert(HC:typing_cost(typing_run d)C)by
        (eapply context_cost_mono;[exact IH|apply work_mono;unfold h;source_arithmetic]);clear IH
    | forall N,equality_size ?d<=N->_=>
      assert(HB:equality_size d<=N)by(source_arithmetic);
      pose proof(equality_capacity _ _ _ _ _ d N HB)as HM;fold M in HM;
      let HW:=fresh "HW" in pose proof(evidence_work _ _ _ _ _ d N HB)as HW;
      let HE:=fresh "HE" in assert(HE:snd(evidence_run d)<=C)by
        (eapply Nat.le_trans;[exact HW|apply work_mono;unfold h;source_arithmetic]);clear HW;
      specialize(IH N HB);
      assert(HC:equality_cost(equality_run d)C)by
        (eapply context_cost_mono;[exact IH|apply work_mono;unfold h;source_arithmetic]);clear IH
    end
  end.
Ltac unpack_work :=
  repeat match goal with
  | H:context_data_mass(fst(context_run ?d))_|-_=>let D:=fresh "D" in let c:=fresh "cost" in
    destruct(context_run d)as[D c];cbn [fst snd] in *
  | H:typing_data_mass(fst(typing_run ?d))_|-_=>let D:=fresh "D" in let P:=fresh "P" in let c:=fresh "cost" in
    destruct(typing_run d)as[[D P]c];cbn [fst snd] in *
  | H:equality_data_mass(fst(equality_run ?d))_ /\ _|-_=>destruct H as[? ?]
  | H:equality_data_mass(fst(equality_run ?d))_|-_=>let D:=fresh "D" in let P:=fresh "P" in let c:=fresh "cost" in
    destruct(equality_run d)as[[D P]c];cbn [fst snd] in *
  end;
  repeat match goal with
  | H:typing_data_mass _ _|-_=>destruct H as[? [? ?]]
  | H:equality_data_mass _ _|-_=>destruct H as[? [? [? ?]]]
  | H:context_cost _ _ _|-_=>destruct H as[? ?]
  | H:typing_cost _ _|-_=>destruct H as[? ?]
  | H:equality_cost _ _|-_=>destruct H as[? ?]
  end;cbn [fst snd] in *.

Theorem compiler_work:
  (forall n G(d:@wf n G)N,context_size d<=N->
    context_cost(fst(context_run d))(snd(context_run d))(work_budget(budget N N)(context_size d))) /\
  (forall n G t A(d:@typ n G t A)N,typing_size d<=N->
    typing_cost(typing_run d)(work_budget(budget N N)(typing_size d))) /\
  (forall n G t u A(d:@equal n G t u A)N,equality_size d<=N->
    equality_cost(equality_run d)(work_budget(budget N N)(equality_size d))).
Proof.
  apply certificate_induction;intros.
  all: match goal with HN:?s <= ?N|-_=>
    try match goal with |- equality_cost(equality_run ?d)_=>
      pose proof(equality_capacity _ _ _ _ _ d N HN)as[HOutput _]end;
    set(h:=Nat.pred s);assert(HS:s=S h)by(unfold h;source_arithmetic);
    rewrite HS,work_step;set(M:=budget N N);set(C:=work_budget M h);
    pose proof(work_seed M h)as HSeed;fold C in HSeed;
    pose proof(budget_seed N N)as HMass;fold M in HMass;
    child_work N M h C;try fold M in HOutput;clearbody M;clearbody h;clearbody C;clear HS
  end.
  all: cbn [context_run typing_run equality_run] in *;unpack_work.
  all: try match goal with |- context[product_run ?p]=>
    pose proof(product_work _ p)as Hscan;
    destruct(product_run p)as[parts pc]eqn:Escan;
    destruct parts as[parts|];
    try(assert(Hparts:certificate_mass(domain_certificate parts)+certificate_mass(codomain_certificate parts)<=certificate_mass p)by
      (apply product_data_mass;rewrite Escan;reflexivity))
  end.
  all: unfold typing_cost,equality_cost,context_cost in *;cbn [fst snd] in *.
  all: try match goal with H:equality_data_mass _ _|-_=>
    unfold equality_data_mass in H;
    cbn [fst snd data_left data_right data_equality_classifier certificate_mass] in H;
    destruct H as[? [? [? ?]]]
  end.
  all: cbn [fst snd data_left data_right data_equality_classifier certificate_mass] in *.
  all: cbn [context_size typing_size equality_size] in *;unfold local_mass in *;
    cbn [judgment_mass instance_mass conclusion context_mass nodes] in *.
  all: pose proof(small_power(S M)1 ltac:(lia))as HData;
    rewrite Nat.pow_1_r in HData;unfold worker_base in HData.
  all: rewrite ?evidence_value in *.
  all: repeat match goal with |- context[snd(substitution_run ?G ?p ?q ?u)]=>
    let H:=fresh "Hsub" in let z:=fresh "subcost" in let E:=fresh "E" in
    assert(H:snd(substitution_run G p q u)<=worker_work(S M))by(apply substitution_envelope_data;lia);
    remember(snd(substitution_run G p q u))as z eqn:E in *;clear E
  | |- context[snd(binder_run ?G ?A ?A' ?a ?pA ?e ?p)]=>
    let H:=fresh "Hb" in let z:=fresh "bindcost" in let E:=fresh "E" in
    assert(H:snd(binder_run G A A' a pA e p)<=worker_work(S M))by(apply binder_envelope;lia);
    remember(snd(binder_run G A A' a pA e p))as z eqn:E in *;clear E
  | |- context[snd(CertificateCongruenceCost.product_run ?e ?f)]=>
    let H:=fresh "Hc" in let z:=fresh "congcost" in let E:=fresh "E" in
    assert(H:snd(CertificateCongruenceCost.product_run e f)<=worker_work(S M))by
      (apply congruence_envelope;cbn [equality_mass];lia);
    remember(snd(CertificateCongruenceCost.product_run e f))as z eqn:E in *;clear E
  | |- context[snd(equal_substitution_run ?B ?e)]=>
    let H:=fresh "He" in let z:=fresh "eqcost" in let E:=fresh "E" in
    assert(H:snd(equal_substitution_run B e)<=worker_work(S M))by
      (apply equality_substitution_envelope;rewrite ?equal_substitution_value in *;cbn [equality_mass];lia);
    remember(snd(equal_substitution_run B e))as z eqn:E in *;clear E
  | |- context[snd(substCosted ?t ?u)]=>
    let H:=fresh "Hs" in let z:=fresh "substcost" in let E:=fresh "E" in
    assert(H:snd(substCosted t u)<=worker_work(S M))by(apply subst_envelope;lia);
    remember(snd(substCosted t u))as z eqn:E in *;clear E
  | |- context[snd(variable_run ?G ?i)]=>
    let H:=fresh "Hv" in let z:=fresh "varcost" in let E:=fresh "E" in
    assert(H:snd(variable_run G i)<=worker_work(S M))by(apply variable_envelope;lia);
    remember(snd(variable_run G i))as z eqn:E in *;clear E
  end.
  all: split.
  all: try solve[lia].
  all: try solve[let i:=fresh "i" in intro i;inversion i].
  all: try solve[let i:=fresh "i" in intro i;match goal with H:forall j,_<=_|-_=>pose proof(H i);lia end].
  all: try solve[match goal with |-context[snd(?D ?i)]=>assert(Hlookup:snd(D i)<=C)by eauto;lia end].
  all: try solve[let i:=fresh "i" in intro i;eapply Nat.le_trans;[apply extension_work with(M:=M)(C:=C);eassumption|lia]].
Qed.

Lemma worker_seed_tower M:32<=M->worker_work(S M)+32<=tower 3(M+32).
Proof.
  intro HM;set(E:=M+32);assert(HE:32<=E)by(unfold E;lia).
  assert(Hbase:worker_base(S M)<=E^2)by(unfold worker_base,E;cbn [Nat.pow];nia).
  assert(Hcoef:128*64<=E^3)by(cbn [Nat.pow];nia).
  assert(Hwork:worker_work(S M)<=E^19).
  { unfold worker_work;replace 19 with(3+2*8)by lia;rewrite Nat.pow_add_r,Nat.pow_mul_r.
    apply Nat.mul_le_mono;[exact Hcoef|apply Nat.pow_le_mono_l;exact Hbase]. }
  assert(Hpow:E<=E^19)by(apply self_power;lia).
  eapply Nat.le_trans with(m:=E^20).
  - rewrite (Nat.pow_succ_r' E 19);nia.
  - eapply Nat.le_trans with(m:=step_budget 16 E).
    + unfold step_budget;apply Nat.pow_le_mono;lia.
    + apply step_budget_tower;unfold E;lia.
Qed.
Lemma sixteen_le_power x:8<=x->16*x<=2^x.
Proof. intro H;induction H;[cbn [Nat.pow];lia|rewrite Nat.pow_succ_r';nia]. Qed.
Theorem work_budget_tower M h:32<=M->work_budget M h<=tower(h+3)(M+32).
Proof.
  intro HM;induction h.
  - unfold work_budget;rewrite Nat.pow_0_r,Nat.mul_1_r;apply worker_seed_tower;exact HM.
  - rewrite work_step;eapply Nat.le_trans with(m:=2^(work_budget M h)).
    + apply sixteen_le_power;pose proof(work_seed M h);lia.
    + change(2^(work_budget M h)<=2^(tower(h+3)(M+32)));apply Nat.pow_le_mono_r;lia.
Qed.
Theorem full_work_tower n G t A(d:@typ n G t A)N:typing_size d<=N->
  snd(typing_run d)<=tower(4*N+4)(N+32).
Proof.
  intro HN;pose proof(proj1(proj1(proj2 compiler_work) _ _ _ _ d N HN))as Hwork.
  pose proof(budget_seed N N)as HM.
  eapply Nat.le_trans;[exact Hwork|].
  eapply Nat.le_trans;[apply work_mono;exact HN|].
  eapply Nat.le_trans;[apply work_budget_tower;lia|].
  assert(Hbase:budget N N+32<=tower 1(budget N N)).
  { change(budget N N+32<=2^(budget N N));pose proof(double_le_power(budget N N)ltac:(lia));lia. }
  eapply Nat.le_trans;[apply tower_monotone;exact Hbase|].
  rewrite <- tower_composition.
  eapply Nat.le_trans;[apply tower_monotone,budget_tower|].
  rewrite <- tower_composition;replace(N+3+1+3*N)with(4*N+4)by lia;reflexivity.
Qed.

End ExplicitCompilerWork.

Print Assumptions ExplicitCompilerWork.evidence_work.
Print Assumptions ExplicitCompilerWork.compiler_work.
Print Assumptions ExplicitCompilerWork.full_work_tower.
