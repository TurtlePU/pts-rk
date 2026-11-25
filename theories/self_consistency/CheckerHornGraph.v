(** A concrete, output-neutral Horn graph of the ORIGINAL certificate
    checker.  Facts inspect only local Truth/Compare leaves; conjunction
    contributes all four Boolean cases.  Both root outputs are retained for
    every size-admitted raw input, including rejected and malformed inputs.

    This is an executable NATIVE graph compiler, not an internal parser or
    a uniform PTS program constructing the graph from a represented budget.
    Raw-query atoms retain complete source syntax even when residual checker
    expressions coincide.  No clause is admitted by whole-checker success,
    native typing, a model, or consistency. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From PTSrk.Combinatory Require Import GroundHorn FiniteHorn FiniteModelSoundness.
From PTSrk.SelfConsistency Require Import StructuralCodes CertificateSerialization
  FiniteCodeFragments CheckerComparisons CheckerSourceGraph.
Import ListNotations.

Module CheckerHornGraph.
Module CC := CheckerComparisons.CheckerComparisons.
Module SG := CheckerSourceGraph.CheckerSourceGraph.
Module NC := NativeProofCodes.NativeProofCodes.
Module F := FiniteModelSoundness.
Module H := FiniteHorn.
Module GH := GroundHorn.

Inductive Atom : Type :=
| Eval : CC.Expr -> bool -> Atom
| RawQuery : code -> bool -> Atom
| BottomQuery : code -> bool -> Atom.
Definition Clause := (list Atom * Atom)%type.

Definition expr_eq_dec : forall x y : CC.Expr, {x = y} + {x <> y}.
Proof. decide equality; [apply Bool.bool_dec | apply code_eq_dec | apply code_eq_dec]. Defined.
Definition atom_eq_dec : forall x y : Atom, {x = y} + {x <> y}.
Proof. decide equality; try apply Bool.bool_dec; try apply code_eq_dec; apply expr_eq_dec. Defined.

Definition both_clause x y a b : Clause :=
  ([Eval x a; Eval y b], Eval (CC.Both x y) (a && b)).
Definition local_clauses (e : CC.Expr) : list Clause :=
  match e with
  | CC.Truth b => [([], Eval e b)]
  | CC.Compare x y => [([], Eval e (CC.code_eqb x y))]
  | CC.Both x y => [both_clause x y false false; both_clause x y false true;
      both_clause x y true false; both_clause x y true true]
  end.
Fixpoint expression_clauses (e : CC.Expr) : list Clause :=
  local_clauses e ++ match e with
  | CC.Both x y => expression_clauses x ++ expression_clauses y
  | _ => []
  end.

Definition raw_bridge q b : Clause :=
  ([Eval (CC.raw_check_expression q) b], RawQuery q b).
Definition bottom_bridge q b : Clause :=
  ([Eval (CC.raw_bottom_expression q) b], BottomQuery q b).
Definition roots q : list Clause :=
  [raw_bridge q false; raw_bridge q true;
   bottom_bridge q false; bottom_bridge q true].
Definition entry q : list Clause :=
  expression_clauses (CC.raw_check_expression q) ++
  expression_clauses (CC.raw_bottom_expression q) ++ roots q.
Definition clauses budget : list Clause := flat_map entry (codes budget).

Definition correct (a : Atom) : Prop := match a with
  | Eval e b => CC.eval e = b
  | RawQuery q b => raw_check q = b
  | BottomQuery q b => raw_bottom_check q = b
  end.
Definition truth (a : Atom) : bool := match a with
  | Eval e b => Bool.eqb (CC.eval e) b
  | RawQuery q b => Bool.eqb (raw_check q) b
  | BottomQuery q b => Bool.eqb (raw_bottom_check q) b
  end.

Theorem truth_exact a : truth a = true <-> correct a.
Proof. destruct a; apply Bool.eqb_true_iff. Qed.

Theorem local_model e : H.Model (local_clauses e) correct.
Proof.
  destruct e; intros ps a HR HP; cbn [local_clauses both_clause] in HR;
    repeat destruct HR as [HR | HR]; try contradiction;
    inversion HR; subst; cbn [correct CC.eval]; try reflexivity.
  all: repeat match goal with
    | H : Forall _ (_ :: _) |- _ => inversion H; clear H; subst
    end; cbn [correct] in *;
    repeat match goal with H : CC.eval ?e = ?b |- context [CC.eval ?e] => rewrite H end;
    reflexivity.
Qed.

Lemma model_append cs ds : H.Model cs correct -> H.Model ds correct ->
  H.Model (cs ++ ds) correct.
Proof.
  intros HC HD ps a HR HP; apply in_app_iff in HR as [HR|HR];
    [eapply HC | eapply HD]; eassumption.
Qed.
Theorem expression_model e : H.Model (expression_clauses e) correct.
Proof.
  induction e; cbn [expression_clauses]; apply model_append;
    try apply local_model.
  - intros ps a H; contradiction.
  - intros ps a H; contradiction.
  - now apply model_append.
Qed.
Theorem roots_model q : H.Model (roots q) correct.
Proof.
  intros ps a HR HP; cbn [roots raw_bridge bottom_bridge] in HR.
  repeat destruct HR as [HR|HR]; try contradiction;
    inversion HR; subst; inversion HP; subst;
    cbn [correct] in *;
    rewrite ?CC.eval_raw_check_expression, ?CC.eval_raw_bottom_expression in *;
    assumption.
Qed.
Theorem entry_model q : H.Model (entry q) correct.
Proof.
  unfold entry; apply model_append; [apply expression_model|].
  apply model_append; [apply expression_model|apply roots_model].
Qed.
Theorem correct_model budget : H.Model (clauses budget) correct.
Proof.
  intros ps a HR HP; apply in_flat_map in HR as [q [_ HR]].
  exact (entry_model q ps a HR HP).
Qed.
Theorem graph_model budget : H.Model (clauses budget) (fun a => truth a = true).
Proof.
  intros ps a HR HP; apply truth_exact; eapply correct_model; [exact HR|].
  eapply Forall_impl; [|exact HP]; intros x HX; now apply truth_exact.
Qed.
Theorem derivation_correct budget a : H.Derives (clauses budget) a -> correct a.
Proof. intro HD; exact (GH.derivation_sound _ _ HD correct (correct_model budget)). Qed.

Theorem both_clause_present x y a b :
  In (both_clause x y a b) (local_clauses (CC.Both x y)).
Proof. destruct a, b; cbn [local_clauses In]; auto. Qed.

(** Construction does not extract a witness from Prop: the recursive source
    expression determines the proof tree; list membership is proof-only. *)
Fixpoint expression_proof (cs : list Clause) (e : CC.Expr) :
  incl (expression_clauses e) cs -> F.Proof cs (Eval e (CC.eval e)).
Proof.
  intro HI; destruct e as [b|x y|x y].
  - eapply F.use_clause with (ps := []).
    + apply HI; cbn [expression_clauses local_clauses CC.eval In List.app]; auto.
    + constructor.
  - eapply F.use_clause with (ps := []).
    + apply HI; cbn [expression_clauses local_clauses CC.eval In List.app]; auto.
    + constructor.
  - eapply F.use_clause with (ps := [Eval x (CC.eval x); Eval y (CC.eval y)]).
    + apply HI; apply in_or_app; left; apply both_clause_present.
    + constructor.
      * apply expression_proof; intros c HC; apply HI.
        apply in_or_app; right; apply in_or_app; now left.
      * constructor; [|constructor].
        apply expression_proof; intros c HC; apply HI.
        apply in_or_app; right; apply in_or_app; now right.
Defined.

Theorem entry_included budget q : In q (codes budget) -> incl (entry q) (clauses budget).
Proof.
  intros HQ c HC; apply in_flat_map; exists q; split; assumption.
Qed.
Theorem raw_bridge_present budget q b : In q (codes budget) ->
  In (raw_bridge q b) (clauses budget).
Proof.
  intro HQ; apply (entry_included budget q HQ); unfold entry.
  apply in_or_app; right; apply in_or_app; right.
  destruct b; cbn [roots In]; auto.
Qed.
Theorem bottom_bridge_present budget q b : In q (codes budget) ->
  In (bottom_bridge q b) (clauses budget).
Proof.
  intro HQ; apply (entry_included budget q HQ); unfold entry.
  apply in_or_app; right; apply in_or_app; right.
  destruct b; cbn [roots In]; auto.
Qed.
Theorem raw_expression_included budget q : In q (codes budget) ->
  incl (expression_clauses (CC.raw_check_expression q)) (clauses budget).
Proof.
  intros HQ c HC; apply (entry_included budget q HQ); unfold entry.
  apply in_or_app; now left.
Qed.
Theorem bottom_expression_included budget q : In q (codes budget) ->
  incl (expression_clauses (CC.raw_bottom_expression q)) (clauses budget).
Proof.
  intros HQ c HC; apply (entry_included budget q HQ); unfold entry.
  apply in_or_app; right; apply in_or_app; now left.
Qed.

Definition raw_proof budget q (HQ : In q (codes budget)) :
  F.Proof (clauses budget) (RawQuery q (raw_check q)).
Proof.
  eapply F.use_clause; [apply raw_bridge_present, HQ|].
  constructor; [|constructor].
  rewrite <- CC.eval_raw_check_expression.
  apply expression_proof, raw_expression_included, HQ.
Defined.
Definition bottom_proof budget q (HQ : In q (codes budget)) :
  F.Proof (clauses budget) (BottomQuery q (raw_bottom_check q)).
Proof.
  eapply F.use_clause; [apply bottom_bridge_present, HQ|].
  constructor; [|constructor].
  rewrite <- CC.eval_raw_bottom_expression.
  apply expression_proof, bottom_expression_included, HQ.
Defined.

Theorem raw_query_exact budget q b : code_size q <= budget ->
  (H.Derives (clauses budget) (RawQuery q b) <-> raw_check q = b).
Proof.
  intro HQ; split; [apply derivation_correct|].
  intros <-; apply F.proof_derivable, raw_proof, codes_spec, HQ.
Qed.
Theorem bottom_query_exact budget q b : code_size q <= budget ->
  (H.Derives (clauses budget) (BottomQuery q b) <-> raw_bottom_check q = b).
Proof.
  intro HQ; split; [apply derivation_correct|].
  intros <-; apply F.proof_derivable, bottom_proof, codes_spec, HQ.
Qed.
Theorem raw_proof_exact budget q b : code_size q <= budget ->
  (inhabited (F.Proof (clauses budget) (RawQuery q b)) <-> raw_check q = b).
Proof. intro HQ; rewrite F.proof_exact; now apply raw_query_exact. Qed.
Theorem bottom_proof_exact budget q b : code_size q <= budget ->
  (inhabited (F.Proof (clauses budget) (BottomQuery q b)) <-> raw_bottom_check q = b).
Proof. intro HQ; rewrite F.proof_exact; now apply bottom_query_exact. Qed.

(** Independent source-graph witnesses recover the literal root clauses.
    Coverage of this graph includes all six rules, contexts and supplied
    conversion instructions; it does not require checker acceptance. *)
Theorem raw_provenance_clause budget q e b : In q (codes budget) ->
  SG.RawGraph q e -> In ([Eval e b], RawQuery q b) (clauses budget).
Proof.
  intros HQ HE; rewrite (SG.raw_graph_agreement q e HE).
  now apply raw_bridge_present.
Qed.
Theorem bottom_provenance_clause budget q e b : In q (codes budget) ->
  SG.BottomGraph q e -> In ([Eval e b], BottomQuery q b) (clauses budget).
Proof.
  intros HQ HE; rewrite (SG.bottom_graph_agreement q e HE).
  now apply bottom_bridge_present.
Qed.
Theorem raw_provenance_exact budget q e b : code_size q <= budget ->
  SG.RawGraph q e ->
  (H.Derives (clauses budget) (RawQuery q b) <-> CC.eval e = b).
Proof.
  intros HQ HE; rewrite (raw_query_exact budget q b HQ).
  symmetry; now apply SG.raw_graph_output.
Qed.
Theorem bottom_provenance_exact budget q e b : code_size q <= budget ->
  SG.BottomGraph q e ->
  (H.Derives (clauses budget) (BottomQuery q b) <-> CC.eval e = b).
Proof.
  intros HQ HE; rewrite (bottom_query_exact budget q b HQ).
  symmetry; now apply SG.bottom_graph_output.
Qed.

(** These are original-typing adequacy theorems in Rocq, not internal PTS
    soundness.  They bypass the independent Hilbert catalogue altogether. *)
Theorem original_typing_covered {n} (G : Ctx nat n) t A :
  @wf nat RankSorts n G -> @typ nat RankSorts n G t A ->
  exists c p, NC.context c = G /\ NC.matches p t A /\
    H.Derives (clauses (code_size (encode_input c p)))
      (RawQuery (encode_input c p) true).
Proof.
  intros HW HT; destruct (raw_check_complete G t A HW HT) as [c [p [HG [HM HC]]]].
  exists c, p; split; [exact HG|split; [exact HM|]].
  apply raw_query_exact; [reflexivity|exact HC].
Qed.
Theorem raw_query_original_typing budget q :
  H.Derives (clauses budget) (RawQuery q true) ->
  exists n (c : NC.ContextCode n) (p : NC.Certificate n),
    decode_input q = Some (existT _ n (c,p)) /\
    inhabited (@wf nat RankSorts n (NC.context c)) /\
    @typ nat RankSorts n (NC.context c) (NC.subject p) (NC.type p).
Proof. intro H; apply raw_check_sound; exact (derivation_correct budget _ H). Qed.
Theorem original_bottom_covered t : @typ nat RankSorts 0 ε t NC.Bottom ->
  exists q, H.Derives (clauses (code_size q)) (BottomQuery q true).
Proof.
  intro HT; destruct (raw_bottom_complete t HT) as [q HQ].
  exists q; apply bottom_query_exact; [reflexivity|exact HQ].
Qed.
Theorem bottom_query_original_typing budget q :
  H.Derives (clauses budget) (BottomQuery q true) ->
  exists t, @typ nat RankSorts 0 ε t NC.Bottom.
Proof. intro H; apply (raw_bottom_sound q); exact (derivation_correct budget _ H). Qed.

Theorem clauses_monotone b d : b <= d -> incl (clauses b) (clauses d).
Proof.
  intros HBD c HC; apply in_flat_map in HC as [q [HQ HC]].
  apply in_flat_map; exists q; split; [eapply codes_monotone; eassumption|exact HC].
Qed.
Theorem raw_query_injective q r b c : RawQuery q b = RawQuery r c -> q = r /\ b = c.
Proof. intro H; inversion H; auto. Qed.
Theorem bottom_query_injective q r b c : BottomQuery q b = BottomQuery r c -> q = r /\ b = c.
Proof. intro H; inversion H; auto. Qed.
Theorem packed_query_injective v w b c :
  RawQuery (encode_packed v) b = RawQuery (encode_packed w) c -> v = w /\ b = c.
Proof.
  intro H; apply raw_query_injective in H as [H E]; split; [now apply encode_input_injective|exact E].
Qed.
Theorem certificate_query_injective (p q : NativeProofCodes.NativeProofCodes.Certificate 0) b c :
  BottomQuery (encode_certificate p) b = BottomQuery (encode_certificate q) c -> p = q /\ b = c.
Proof.
  intro H; apply bottom_query_injective in H as [H E]; split;
    [now apply encode_certificate_injective|exact E].
Qed.

(** Regression statements do not enumerate enormous bounded domains. *)
Theorem malformed_raw_covered q : decode_input q = None ->
  H.Derives (clauses (code_size q)) (RawQuery q false).
Proof. intro HQ; apply raw_query_exact; [reflexivity|unfold raw_check; now rewrite HQ]. Qed.
Theorem malformed_bottom_covered q : decode_certificate q 0 = None ->
  H.Derives (clauses (code_size q)) (BottomQuery q false).
Proof. intro HQ; apply bottom_query_exact; [reflexivity|unfold raw_bottom_check; now rewrite HQ]. Qed.

Example accepted_source_covered :
  let q := encode_input NC.EmptyContext (NC.SortRule 0) in
  H.Derives (clauses (code_size q)) (RawQuery q true).
Proof. cbn zeta; apply raw_query_exact; reflexivity. Qed.
Example rejected_scoped_source_covered :
  let q := encode_input NC.EmptyContext CC.bad_application in
  H.Derives (clauses (code_size q)) (RawQuery q false).
Proof. cbn zeta; apply raw_query_exact; reflexivity. Qed.
Example accepted_source_wrong_output_excluded :
  let q := encode_input NC.EmptyContext (NC.SortRule 0) in
  ~ H.Derives (clauses (code_size q)) (RawQuery q false).
Proof. cbn zeta; intro H; apply derivation_correct in H; discriminate. Qed.
Example rejected_source_wrong_output_excluded :
  let q := encode_input NC.EmptyContext CC.bad_application in
  ~ H.Derives (clauses (code_size q)) (RawQuery q true).
Proof. cbn zeta; intro H; apply derivation_correct in H; discriminate. Qed.
Example distinct_sources_stay_distinct :
  RawQuery (encode_input NC.EmptyContext (NC.SortRule 0)) true <>
  RawQuery (encode_input NC.EmptyContext (NC.SortRule 1)) true.
Proof. discriminate. Qed.

End CheckerHornGraph.
