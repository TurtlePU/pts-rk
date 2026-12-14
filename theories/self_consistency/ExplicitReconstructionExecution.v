(** Execution of accepted-source reconstruction. Boolean acceptance supplies
    erased equations only. Decoding, conclusion computation and recursive
    reconstruction all carry their actual operation counts. *)
From Stdlib Require Import Bool.Bool Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes ExplicitJudgments ExplicitRuleCodes
  ExplicitProofChecker ExplicitProofReconstruction ExplicitSourceRoundtrip ExplicitSourceSize
  ExplicitDecoderExecution ExplicitRuleExecution CertificateWorkEnvelope ExplicitCompilerWork.
Import ListNotations.

Module ExplicitReconstructionExecution.
Import ExplicitJudgments.ExplicitJudgments ExplicitRuleCodes.ExplicitRuleCodes
  ExplicitProofChecker.ExplicitProofChecker ExplicitProofReconstruction.ExplicitProofReconstruction
  ExplicitSourceRoundtrip.ExplicitSourceRoundtrip ExplicitSourceSize.ExplicitSourceSize
  ExplicitDecoderExecution.ExplicitDecoderExecution ExplicitRuleExecution.ExplicitRuleExecution
  CertificateWorkEnvelope.CertificateWorkEnvelope ExplicitCompilerWork.ExplicitCompilerWork.

Fixpoint children_run (rec:code->bool)
  (get:forall c,rec c=true->raw_derivation(claim c)*nat)
  (js:list judgment)(ps:list code):check_children rec js ps=true->premise_data js*nat.
Proof.
  destruct js as[|j js],ps as[|p ps];cbn [check_children];intro H;try discriminate;[exact(tt,1)|].
  apply andb_true_iff in H as[H HT];apply andb_true_iff in H as[HC HP];apply code_eqb_true in HC.
  pose(d:=get p HP);pose(ds:=children_run rec get js ps HT).
  exact((recover_claim(claim p)j(fst d)HC,fst ds),4+snd d+snd ds).
Defined.

Fixpoint tree_run fuel c:check_tree fuel c=true->raw_derivation(claim c)*nat.
Proof.
  destruct fuel as[|fuel],c as[tag|j[tag|r ps]];intro H;try discriminate.
  cbn [check_tree] in H.
  rewrite <- instance_value,<-list_value in H.
  destruct(instance_run r)as[[ri|]rc]eqn:ER;[|discriminate].
  destruct(list_run ps)as[[children|]pc]eqn:EP;[|discriminate].
  cbn [fst] in H;apply andb_true_iff in H as[E HC];apply code_eqb_true in E.
  pose(pr:=premises_run ri).
  pose(ds:=children_run (check_tree fuel)(tree_run fuel)(fst pr)children HC).
  pose(cr:=conclusion_run ri).
  refine((existT _ (fst cr) (_,eq_rect_r derivation(build_rule ri(fst ds))(conclusion_value ri))),
    37+rc+pc+snd pr+snd ds+snd cr).
  exact(eq_trans(f_equal encode_judgment(conclusion_value ri))(eq_sym E)).
Defined.

Lemma quote_transport j k(E:j=k)(d:derivation k):
  quote_derivation j(eq_rect_r derivation d E)=quote_derivation k d.
Proof. destruct E;reflexivity. Qed.
Lemma run_children_quote rec get
  (HG:forall c H,quote_raw(claim c)(fst(get c H))=c):
  forall js ps H,quote_premises js(fst(children_run rec get js ps H))=ps.
Proof.
  induction js as[|j js IH];intros[|p ps]H;try discriminate;[reflexivity|].
  cbn [children_run quote_premises].
  repeat first[progress cbn [fst snd]|
    match goal with |-context[match ?H with conj _ _=>_ end]=>destruct H end].
  rewrite claim_quote,HG;f_equal;apply IH.
Qed.
Theorem run_quote fuel c(H:check_tree fuel c=true):quote_raw(claim c)(fst(tree_run fuel c H))=c.
Proof.
  revert c H;induction fuel as[|fuel IH];intros c H;[discriminate|].
  destruct c as[tag|j[tag|r ps]];try discriminate.
  cbn [tree_run].
  generalize(instance_value r);intro HR;generalize(list_value ps);intro HP.
  pose proof H as Hcheck;cbn [check_tree] in Hcheck;rewrite <-HR,<-HP in Hcheck.
  destruct(instance_run r)as[[ri|]rc]eqn:ER;[|discriminate].
  destruct(list_run ps)as[[children|]pc]eqn:EP;[|discriminate].
  cbn [fst] in HR,HP.
  pose proof(proj1(andb_true_iff _ _)Hcheck)as[HC Hchildren];apply code_eqb_true in HC.
  repeat first[progress cbn [quote_raw projT1 projT2 fst snd premises_run]|
    match goal with |-context[match ?H with conj _ _=>_ end]=>destruct H end].
  unfold quote_raw at 1;cbn [projT1 projT2 fst snd].
  rewrite quote_transport,build_quote,run_children_quote by exact IH.
  unfold node;rewrite(instance_decode_encode _ _ (eq_sym HR)),(list_decode_encode _ _ (eq_sym HP)),<-HC.
  reflexivity.
Qed.

Lemma children_length rec js ps:check_children rec js ps=true->length ps=length js.
Proof. rewrite children_spec;intro H;induction H;cbn [length];congruence. Qed.
Lemma fields_member p ps:In p ps->code_size p<=fields_size ps.
Proof. induction ps as[|a ps IH];cbn [In fields_size];[tauto|];intros[<-|H];[lia|specialize(IH H);lia]. Qed.

Lemma children_work rec get N K
  (HG:forall c H,code_size c<=N->snd(get c H)<=K):
  forall js ps H,fields_size ps<=N->snd(children_run rec get js ps H)<=1+(K+4)*length ps.
Proof.
  induction js as[|j js IH];intros[|p ps]H HS;try discriminate;[cbn [children_run snd length];lia|].
  cbn [children_run].
  repeat first[progress cbn [fst snd]|
    match goal with |-context[match ?H with conj _ _=>_ end]=>destruct H end].
  cbn [fields_size] in HS;cbn [length].
  match goal with |-context[snd(get p ?HP)]=>pose proof(HG p HP ltac:(lia))end.
  match goal with |-context[snd(children_run rec get js ps ?HP)]=>pose proof(IH ps HP ltac:(lia))end.
  lia.
Qed.

Lemma instance_allowance c N:code_size c<=N->snd(instance_run c)<=worker_work(S N).
Proof.
  intro H;eapply Nat.le_trans;[apply instance_work|].
  eapply Nat.le_trans with(m:=(128*64)*(worker_base(S N))^4).
  - apply Nat.mul_le_mono_l,Nat.pow_le_mono_l;unfold worker_base;lia.
  - apply polynomial_absorb;lia.
Qed.
Lemma list_allowance c N:code_size c<=N->snd(list_run c)<=worker_work(S N).
Proof.
  intro H;eapply Nat.le_trans;[apply list_work|].
  eapply Nat.le_trans with(m:=3*(worker_base(S N))^1).
  - rewrite Nat.pow_1_r;unfold worker_base;lia.
  - apply polynomial_absorb;lia.
Qed.
Lemma conclusion_allowance r N:instance_mass r<=N->snd(conclusion_run r)<=worker_work(S N).
Proof.
  intro H;eapply Nat.le_trans;[apply conclusion_work;exact H|].
  eapply Nat.le_trans with(m:=32*(worker_base(S N))^4).
  - apply Nat.mul_le_mono_l,Nat.pow_le_mono_l;unfold worker_base;lia.
  - apply polynomial_absorb;lia.
Qed.

Theorem tree_work fuel:forall c H N,code_size c<=N->snd(tree_run fuel c H)<=work_budget N fuel.
Proof.
  induction fuel as[|fuel IH];intros c H N HN;[discriminate|].
  destruct c as[tag|j[tag|r ps]];try discriminate.
  rewrite work_step;pose proof(work_seed N fuel)as HSeed.
  cbn [tree_run];generalize(instance_value r);intro HR;generalize(list_value ps);intro HP.
  pose proof H as Hcheck;cbn [check_tree] in Hcheck;rewrite <-HR,<-HP in Hcheck.
  destruct(instance_run r)as[[ri|]rc]eqn:ER;[|discriminate].
  destruct(list_run ps)as[[children|]pc]eqn:EP;[|discriminate].
  cbn [fst] in HR,HP.
  pose proof(instance_allowance r N ltac:(cbn [code_size] in HN;lia))as Hrc;rewrite ER in Hrc.
  pose proof(list_allowance ps N ltac:(cbn [code_size] in HN;lia))as Hpc;rewrite EP in Hpc.
  assert(Hri:instance_mass ri<=N).
  { pose proof(instance_mass_encoded ri)as HM;rewrite(instance_decode_encode r ri(eq_sym HR))in HM;
      cbn [code_size] in HN;lia. }
  pose proof(conclusion_allowance ri N Hri)as Hcc.
  assert(Hchildren:fields_size children<=N).
  { pose proof(list_size ps children ltac:(rewrite EP;reflexivity));cbn [code_size] in HN;lia. }
  repeat first[progress cbn [fst snd premises_run]|
    match goal with |-context[match ?H with conj _ _=>_ end]=>destruct H end].
  match goal with |-context[snd(children_run _ _ _ _ ?HC)]=>
    pose proof(children_work (check_tree fuel)(tree_run fuel) N (work_budget N fuel)
      ltac:(intros;apply IH;assumption) _ _ HC Hchildren)as Hwork;
    pose proof(children_length _ _ _ HC)as Hlen end.
  pose proof(premises_length ri)as Hcount;cbn [fst snd] in *;nia.
Qed.

Fixpoint size_run c:nat*nat:=match c with
  Atom _=>(1,1)|Pair a b=>let ar:=size_run a in let br:=size_run b in
    (1+fst ar+fst br,3+snd ar+snd br)end.
Theorem size_value c:fst(size_run c)=code_size c.
Proof. induction c;cbn [size_run code_size fst];lia. Qed.
Theorem size_work c:snd(size_run c)<=3*code_size c.
Proof. induction c;cbn [size_run code_size snd];lia. Qed.

Definition recover_run c(H:check c=true):raw_derivation(claim c)*nat:=
  let s:=size_run c in
  let r:=tree_run(fst s)c(eq_ind_r(fun k=>check_tree k c=true)H(size_value c))in
  (fst r,1+snd s+snd r).
Theorem recover_run_quote c H:quote_raw(claim c)(fst(recover_run c H))=c.
Proof. unfold recover_run;cbn [fst];apply run_quote. Qed.
Theorem recover_work c H N:code_size c<=N->
  snd(recover_run c H)<=work_budget(N+32)(S(code_size c)).
Proof.
  intro HN;unfold recover_run;cbn [snd].
  match goal with |-context[snd(tree_run _ _ ?HC)]=>
    assert(HR:snd(tree_run _ c HC)<=work_budget(N+32)(code_size c))by
      (eapply Nat.le_trans;[exact(tree_work _ c HC (N+32)ltac:(lia))|
        apply work_mono;rewrite size_value;lia])end.
  pose proof(size_work c)as HS.
  pose proof(work_seed (N+32)(code_size c))as HB.
  pose proof(small_power(S(N+32))1 ltac:(lia))as HD;rewrite Nat.pow_1_r in HD;unfold worker_base in HD.
  rewrite work_step;lia.
Qed.
Theorem reconstruction_tower c H N:code_size c<=N->
  snd(recover_run c H)<=tower(N+4)(N+64).
Proof.
  intro HN;eapply Nat.le_trans;[apply recover_work;exact HN|].
  eapply Nat.le_trans with(m:=work_budget(N+32)(S N));[apply work_mono;lia|].
  replace(N+64)with(N+32+32)by lia;replace(N+4)with(S N+3)by lia.
  apply work_budget_tower;lia.
Qed.

End ExplicitReconstructionExecution.
Print Assumptions ExplicitReconstructionExecution.run_quote.
Print Assumptions ExplicitReconstructionExecution.children_work.
Print Assumptions ExplicitReconstructionExecution.tree_work.
Print Assumptions ExplicitReconstructionExecution.recover_run_quote.
Print Assumptions ExplicitReconstructionExecution.reconstruction_tower.
