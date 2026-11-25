(** Input-only numerical envelopes for the declared all-stage execution
    resource. Application traverses one expansion spine and makes at most one
    lower-stage substitution call. These numerical recurrences never call a
    worker or inspect its outcome. They are not bit-runtime, native-witness,
    or arithmetic-cut closure bounds. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import PositiveNormalizationSyntaxBounds.

Module PositiveNormalizationExecutionEnvelope.
Import PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds.

Definition monotone (f:nat->nat) := forall x y,x<=y->f x<=f y.
Definition inflationary (f:nat->nat) := forall x,x<=f x.
Fixpoint iterate (f:nat->nat)(k x:nat) : nat :=
 match k with 0=>x|S k=>f(iterate f k x)end.

Lemma iterate_mono f : monotone f -> forall k x y,
 x<=y -> iterate f k x<=iterate f k y.
Proof. intros HF k;induction k;intros x y H;cbn[iterate];auto. Qed.
Lemma iterate_inflation f : inflationary f -> forall k x,x<=iterate f k x.
Proof. intros HF k;induction k;intro x;cbn[iterate];[lia|eapply Nat.le_trans;[apply IHk|apply HF]]. Qed.
Lemma iterate_steps f : inflationary f -> forall k l x,
 k<=l -> iterate f k x<=iterate f l x.
Proof. intros HF k l x H;induction H;cbn[iterate];[lia|eapply Nat.le_trans;[exact IHle|apply HF]]. Qed.
Lemma iterate_mono_both f : monotone f -> inflationary f -> forall k l x y,
 k<=l -> x<=y -> iterate f k x<=iterate f l y.
Proof.
 intros HM HI k l x y HK HX;eapply Nat.le_trans;
 [eapply iterate_mono;[exact HM|exact HX]|now apply iterate_steps].
Qed.
Lemma iterate_commute f k x : iterate f k (f x)=f(iterate f k x).
Proof. induction k;cbn[iterate];[reflexivity|now rewrite IHk]. Qed.
Lemma iterate_add f k l x : iterate f k(iterate f l x)=iterate f(k+l)x.
Proof. induction k;cbn[iterate];[reflexivity|now rewrite IHk]. Qed.
Lemma local_mono : monotone primitive_envelope.
Proof. exact primitive_envelope_mono. Qed.
Lemma local_inflation : inflationary primitive_envelope.
Proof. intro x;pose proof(primitive_envelope_inflation x);lia. Qed.

(** A substitution node may invoke its same-stage application callback. All
    recursive sibling resources share the enlarged bound; the callback is not
    evaluated separately merely because another syntax field is visited. *)
Definition sub_step (ap:nat->nat) x :=
 primitive_envelope(primitive_envelope x+ap(primitive_envelope x)).
Lemma sub_step_mono ap : monotone ap -> monotone(sub_step ap).
Proof.
 intros H x y E;unfold sub_step;apply local_mono;apply Nat.add_le_mono;
 [now apply local_mono|apply H;now apply local_mono].
Qed.
Lemma sub_step_local ap x : primitive_envelope x<=sub_step ap x.
Proof.
 unfold sub_step;eapply Nat.le_trans;[|apply local_inflation];lia.
Qed.
Lemma sub_step_inflation ap : inflationary(sub_step ap).
Proof. intro x;eapply Nat.le_trans;[apply local_inflation|apply sub_step_local]. Qed.
Definition substitution_budget (ap:nat->nat) s := iterate(sub_step ap)(2*s)s.
Lemma substitution_budget_mono ap : monotone ap -> monotone(substitution_budget ap).
Proof.
 intros H x y E;unfold substitution_budget;apply iterate_mono_both;
 [now apply sub_step_mono|apply sub_step_inflation|lia|exact E].
Qed.
Lemma substitution_budget_inflation ap : inflationary(substitution_budget ap).
Proof. intro s;apply iterate_inflation,sub_step_inflation. Qed.

(** The single lower-stage substitution bound occurs once, between a local
    pre-spine envelope and a local post-spine envelope. There is no iteration
    of the lower-stage bound at every application expansion node. *)
Definition application_precise (sb:nat->nat) k s :=
 let pre:=iterate primitive_envelope(2*k)s in
 iterate primitive_envelope(2*k)(pre+sb pre).
Definition application_budget (sb:nat->nat) s := application_precise sb s s.
Lemma application_precise_mono sb : monotone sb -> forall k l s t,
 k<=l -> s<=t -> application_precise sb k s<=application_precise sb l t.
Proof.
 intros H k l s t HK HS;unfold application_precise.
 assert(HP:iterate primitive_envelope(2*k)s<=iterate primitive_envelope(2*l)t).
 { apply iterate_mono_both;[apply local_mono|apply local_inflation|lia|exact HS]. }
 apply iterate_mono_both;[apply local_mono|apply local_inflation|lia|].
 apply Nat.add_le_mono;[exact HP|now apply H].
Qed.
Lemma application_budget_mono sb : monotone sb -> monotone(application_budget sb).
Proof. intros H x y E;unfold application_budget;now apply application_precise_mono. Qed.
Lemma application_precise_inflation sb k s : s<=application_precise sb k s.
Proof.
 unfold application_precise.
 pose proof(iterate_inflation primitive_envelope local_inflation (2*k) s)as H.
 eapply Nat.le_trans with(m:=iterate primitive_envelope(2*k)s+sb(iterate primitive_envelope(2*k)s));
 [lia|apply iterate_inflation,local_inflation].
Qed.
Lemma application_budget_inflation sb : inflationary(application_budget sb).
Proof. intro s;apply application_precise_inflation. Qed.

Definition rejected_budget s := primitive_envelope(primitive_envelope s).
Lemma rejected_budget_mono : monotone rejected_budget.
Proof. intros x y H;unfold rejected_budget;now apply local_mono,local_mono. Qed.

Fixpoint numerical_budgets stage : (nat->nat)*(nat->nat) :=
 match stage with
 |0=>(rejected_budget,substitution_budget rejected_budget)
 |S r=>let ap:=application_budget(snd(numerical_budgets r))in
       (ap,substitution_budget ap)
 end.
Definition application_envelope stage := fst(numerical_budgets stage).
Definition substitution_envelope stage := snd(numerical_budgets stage).
Theorem numerical_budgets_monotone stage :
 monotone(application_envelope stage)/\monotone(substitution_envelope stage).
Proof.
 unfold application_envelope,substitution_envelope.
 induction stage as[|r[HA HS]];cbn[numerical_budgets fst snd].
 - split;[apply rejected_budget_mono|apply substitution_budget_mono,rejected_budget_mono].
 - split;[now apply application_budget_mono|now apply substitution_budget_mono,application_budget_mono].
Qed.

(** Every component uses the documented unary numerical-label envelope; the
    final history itself remains serialized over the original finite alphabet. *)
Definition inputs_bounded stage cutoff scope term cert replacement replacement_cert s :=
 1<=s /\ stage<=s /\ cutoff<=s /\ scope<=s /\
 term<=s /\ cert<=s /\ replacement<=s /\ replacement_cert<=s.
Lemma inputs_bounded_mono stage cutoff scope term cert replacement replacement_cert s t :
 inputs_bounded stage cutoff scope term cert replacement replacement_cert s ->
 s<=t -> inputs_bounded stage cutoff scope term cert replacement replacement_cert t.
Proof. unfold inputs_bounded;intros H E;decompose[and]H;repeat split;lia. Qed.
Definition input_envelope stage cutoff scope term cert replacement replacement_cert :=
 1+stage+cutoff+scope+term+cert+replacement+replacement_cert.
Lemma input_envelope_bounds stage cutoff scope term cert replacement replacement_cert :
 inputs_bounded stage cutoff scope term cert replacement replacement_cert
   (input_envelope stage cutoff scope term cert replacement replacement_cert).
Proof. unfold inputs_bounded,input_envelope;repeat split;lia. Qed.

End PositiveNormalizationExecutionEnvelope.
Print Assumptions PositiveNormalizationExecutionEnvelope.numerical_budgets_monotone.
