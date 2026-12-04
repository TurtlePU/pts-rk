(** Finite data for the bounded conversion diagrams. A parallel instruction
    retains every annotation. Traces are checked by literal endpoint matching;
    their construction does not ask for a normal form. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax Confluence.
From PTSrk.NormalizationComplexity Require Import Bounds Rank Literals.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateConversionBounds.
Import ListNotations.

Module CertificateParallelTraces.
Import NativeProofCodes.NativeProofCodes CertificateConversionBounds.CertificateConversionBounds
  RankEstimate.
Import ListNotations.

Inductive instruction : nat -> Type :=
| Stay {n} : Term nat n -> instruction n
| Product {n} : instruction n -> instruction (S n) -> instruction n
| Lambda {n} : instruction n -> instruction (S n) -> instruction n
| Application {n} : instruction n -> instruction n -> instruction n
| Beta {n} : Term nat n -> instruction (S n) -> instruction n -> instruction n.

Fixpoint source {n} (p : instruction n) : Term nat n :=
  match p with
  | Stay t => t | Product p q => Π (source p) (source q)
  | Lambda p q => lam (source p) (source q)
  | Application p q => app (source p) (source q)
  | Beta A p q => app (lam A (source p)) (source q)
  end.
Fixpoint target {n} (p : instruction n) : Term nat n :=
  match p with
  | Stay t => t | Product p q => Π (target p) (target q)
  | Lambda p q => lam (target p) (target q)
  | Application p q => app (target p) (target q)
  | Beta A p q => subst (target p) (target q)
  end.
Fixpoint weight {n} (p : instruction n) : nat :=
  match p with
  | Stay t => S (nodes t)
  | Product p q | Lambda p q | Application p q => S (weight p + weight q)
  | Beta A p q => 1 + nodes A + weight p + weight q
  end.

Theorem instruction_sound n (p : instruction n) :
  par_step nat n (source p) (target p).
Proof.
  induction p; cbn [source target];
    eauto using par_step_refl, par_step_pi, par_step_lam,
      par_step_app, par_step_beta.
Qed.

Theorem instruction_weight n (p : instruction n) : weight p <= 2*nodes (source p).
Proof.
  induction p; cbn [weight source nodes];
    try match goal with t : Term nat _ |- _ => pose proof (nodes_positive t) end; lia.
Qed.

Theorem instruction_complete n (t u : Term nat n) : par_step nat n t u ->
  exists p : instruction n, source p = t /\ target p = u.
Proof.
  intro H; induction H.
  - exists (Stay t); split; reflexivity.
  - destruct IHpar_step1 as [p [SP TP]], IHpar_step2 as [q [SQ TQ]].
    exists (Product p q); cbn [source target]; rewrite SP,TP,SQ,TQ; split; reflexivity.
  - destruct IHpar_step1 as [p [SP TP]], IHpar_step2 as [q [SQ TQ]].
    exists (Lambda p q); cbn [source target]; rewrite SP,TP,SQ,TQ; split; reflexivity.
  - destruct IHpar_step1 as [p [SP TP]], IHpar_step2 as [q [SQ TQ]].
    exists (Application p q); cbn [source target]; rewrite SP,TP,SQ,TQ; split; reflexivity.
  - destruct IHpar_step1 as [p [SP TP]], IHpar_step2 as [q [SQ TQ]].
    exists (Beta T p q); cbn [source target]; rewrite SP,TP,SQ,TQ; split; reflexivity.
Qed.

Fixpoint run {n} (ps : list (instruction n)) (t : Term nat n) : option (Term nat n) :=
  match ps with
  | [] => Some t
  | p::ps => if term_eqb t (source p) then run ps (target p) else None
  end.
Fixpoint trace_weight {n} (ps : list (instruction n)) : nat :=
  match ps with [] => 0 | p::ps => 1 + weight p + trace_weight ps end.

Theorem run_sound n (ps : list (instruction n)) : forall t u,
  run ps t = Some u -> path (length ps) t u.
Proof.
  induction ps as [|p ps IH]; intros t u H; cbn [run length] in H |- *.
  - inversion H; constructor.
  - destruct (term_eqb t (source p)) eqn:E; [|discriminate].
    apply term_eqb_correct in E; subst t.
    econstructor; [apply instruction_sound | apply IH,H].
Qed.

Lemma tower_input k x : x <= tower k x.
Proof.
  induction k; cbn [tower]; [lia |].
  eapply Nat.le_trans; [exact IHk | apply le_power_two].
Qed.
Lemma tower_height a b x : a <= b -> tower a x <= tower b x.
Proof.
  intro H; induction H; [lia |].
  eapply Nat.le_trans; [exact IHle | cbn [tower]; apply le_power_two].
Qed.

Theorem run_weight n (ps : list (instruction n)) : forall t u,
  run ps t = Some u -> trace_weight ps <= 3*length ps*tower (length ps) (nodes t).
Proof.
  induction ps as [|p ps IH]; intros t u H; cbn [run] in H.
  - cbn [trace_weight length]; lia.
  - destruct (term_eqb t (source p)) eqn:E; [|discriminate].
    apply term_eqb_correct in E; subst t; specialize (IH _ _ H).
    assert (HT : tower (length ps) (nodes (target p)) <=
      tower (S (length ps)) (nodes (source p))).
    { rewrite <- tower_step; apply tower_monotone, parallel_nodes,instruction_sound. }
    pose proof (instruction_weight _ p).
    pose proof (tower_input (S (length ps)) (nodes (source p))).
    pose proof (nodes_positive (source p)); cbn [trace_weight length]; nia.
Qed.

Theorem path_trace n k (t u : Term nat n) : path k t u ->
  exists ps : list (instruction n), length ps = k /\ run ps t = Some u /\
    trace_weight ps <= 3*k*tower k (nodes t).
Proof.
  intro H; assert (EX : exists ps : list (instruction n),
    length ps = k /\ run ps t = Some u).
  { induction H.
    - exists []; split; reflexivity.
    - destruct (instruction_complete _ _ _ H) as [p [SP TP]].
      destruct IHpath as [ps [HL HR]].
      exists (p::ps); split; [cbn [length]; now rewrite HL |].
      cbn [run]; rewrite SP,TP; rewrite (proj2 (term_eqb_correct t t) eq_refl); exact HR. }
  destruct EX as [ps [HL HR]]; exists ps; split; [exact HL | split; [exact HR |]].
  rewrite <- HL; apply run_weight with (u := u); exact HR.
Qed.

Theorem checked_join_traces n (e : EqualityCode n) : equality_check e = true ->
  exists u ps qs, length ps = rounds e /\ length qs = rounds e /\
    run ps (equality_source e) = Some u /\ run qs (equality_target e) = Some u /\
    trace_weight ps <= 3*rounds e*tower (rounds e) (nodes (equality_source e)) /\
    trace_weight qs <= 3*rounds e*tower (rounds e) (nodes (equality_target e)).
Proof.
  intro H; destruct (checked_join _ e H) as [u [HS HT]].
  destruct (path_trace _ _ _ _ HS) as [ps [HL [HR HW]]].
  destruct (path_trace _ _ _ _ HT) as [qs [KL [KR KW]]].
  exists u,ps,qs; repeat split; assumption.
Qed.

Lemma parallel_literal n (t u : Term nat n) : par_step nat n t u ->
  maxRankLiteral u <= maxRankLiteral t.
Proof.
  intro H; induction H; cbn [maxRankLiteral]; try lia.
  pose proof (literal_subst f' t'); lia.
Qed.

Theorem path_literal n k (t u : Term nat n) : path k t u ->
  maxRankLiteral u <= maxRankLiteral t.
Proof. intro H; induction H; [lia | pose proof (parallel_literal _ _ _ H); lia]. Qed.

Theorem trace_prefix_bound n (ps qs : list (instruction n)) t v :
  run ps t = Some v ->
  nodes v <= tower (length (ps++qs)) (nodes t) /\
  maxRankLiteral v <= maxRankLiteral t.
Proof.
  intro HR; pose proof (run_sound _ ps _ _ HR) as HP; split.
  - eapply Nat.le_trans; [apply path_nodes,HP |].
    apply tower_height; rewrite length_app; lia.
  - apply path_literal in HP; exact HP.
Qed.

End CertificateParallelTraces.
Print Assumptions CertificateParallelTraces.path_trace.
Print Assumptions CertificateParallelTraces.checked_join_traces.
Print Assumptions CertificateParallelTraces.trace_prefix_bound.
