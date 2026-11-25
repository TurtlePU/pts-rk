(** Executable standard coverage of the concrete guarded-clause interface.
    Clause admission searches the actual faithful graph, never its support
    alone and never a semantic model.  Graph and proof compilation remain
    native Rocq operations; they are not an internal budget-to-graph program. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation Reduction AbstractRewriting Congruence.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes CertificateSerialization
  FiniteCodeFragments CheckerComparisons CheckerHornGraph CheckerClauseRealization
  RepresentedCheckerClauses ClauseDictionaryInterface GuardedClauseAlgebra.
Import ListNotations.

Module CheckerProofRealization.
Import CommonCodes DirectRKernel.Core Structural.
Module C := CheckerHornGraph.CheckerHornGraph.
Module CR := CheckerClauseRealization.CheckerClauseRealization.
Module R := RepresentedCheckerClauses.RepresentedCheckerClauses.
Module D := ClauseDictionaryInterface.ClauseDictionaryInterface.
Module CC := CheckerComparisons.CheckerComparisons.
Module G := GuardedClauseAlgebra.GuardedClauseAlgebra.
Module NC := NativeProofCodes.NativeProofCodes.
Local Notation Typed := (@typ nat RankSorts _).

Definition clause_eq_dec : forall c d : C.Clause, {c=d}+{c<>d}.
Proof. decide equality; [apply C.atom_eq_dec|apply list_eq_dec,C.atom_eq_dec]. Defined.
Fixpoint clause_index (c : C.Clause) (cs : list C.Clause) : nat :=
  match cs with
  | [] => 0
  | d::ds => if clause_eq_dec c d then 0 else S (clause_index c ds)
  end.
Theorem clause_index_exact c cs : In c cs ->
  nth_error cs (clause_index c cs) = Some c.
Proof.
  induction cs as [|d ds IH]; cbn [In clause_index]; [contradiction|].
  destruct (clause_eq_dec c d) as [->|H]; cbn; [reflexivity|].
  intros [E|HI]; [symmetry in E; contradiction|now apply IH].
Qed.

Lemma compile_clause_irrelevant c (H K : CR.bounded c) :
  CR.compile_clause c H = CR.compile_clause c K.
Proof.
  destruct c as [ps h]; destruct ps as [|p [|q [|r ps]]]; try reflexivity.
  exfalso; unfold CR.bounded in H; cbn in H; lia.
Qed.
Lemma compiled_nth cs : forall H i c Hc, nth_error cs i = Some c ->
  nth_error (CR.compile_clauses cs H) i = Some (CR.compile_clause c Hc).
Proof.
  induction cs as [|d ds IH]; intros H [|i] c Hc HI; cbn in HI;
    try discriminate; cbn [CR.compile_clauses nth_error].
  - injection HI as <-; f_equal; apply compile_clause_irrelevant.
  - now apply IH.
Qed.
Definition clause_term c H := R.quote_clause (CR.term_clause (CR.compile_clause c H)).
Definition graph_entries cs H := map R.quote_clause (map CR.term_clause (CR.compile_clauses cs H)).
Theorem clause_term_typed c H : Typed ε (clause_term c H) R.clause_at.
Proof. apply R.quote_clause_typed,CR.term_clause_typed. Qed.
Theorem graph_entries_typed cs H :
  Forall (fun c => Typed ε c R.clause_at) (graph_entries cs H).
Proof.
  unfold graph_entries; apply Forall_map,Forall_map,Forall_forall.
  intros c _; apply R.quote_clause_typed,CR.term_clause_typed.
Qed.
Theorem graph_entries_nth cs H i c Hc : nth_error cs i = Some c ->
  nth_error (graph_entries cs H) i = Some (clause_term c Hc).
Proof. intro HI; unfold graph_entries,clause_term.
  rewrite !nth_error_map,(compiled_nth cs H i c Hc HI); reflexivity. Qed.
Theorem quote_graph_list cs H :
  CR.quote_graph cs H = R.quote_list 4 R.clause_at (graph_entries cs H).
Proof. reflexivity. Qed.

Definition graph_guard cs H c := D.quote_guard R.clause_at (graph_entries cs H) (clause_index c cs).
Theorem graph_guard_typed cs H c Hc : In c cs ->
  Typed ε (graph_guard cs H c)
    (D.guard_at R.clause_at (CR.quote_graph cs H) (clause_term c Hc)).
Proof.
  intro HI; rewrite quote_graph_list; apply D.quote_guard_typed.
  - apply R.clause_at_sorted.
  - apply graph_entries_typed.
  - apply graph_entries_nth,clause_index_exact,HI.
Qed.
Definition clause_guard b c := graph_guard (C.clauses b) (CR.clauses_bounded b) c.
Theorem clause_guard_typed b c Hc : In c (C.clauses b) ->
  Typed ε (clause_guard b c)
    (D.guard_at R.clause_at (CR.quoted b) (clause_term c Hc)).
Proof. apply graph_guard_typed. Qed.

Lemma fact_bounded h : CR.bounded ([],h).
Proof. unfold CR.bounded; cbn; lia. Qed.
Lemma unary_bounded p h : CR.bounded ([p],h).
Proof. unfold CR.bounded; cbn; lia. Qed.
Lemma binary_bounded p q h : CR.bounded ([p;q],h).
Proof. unfold CR.bounded; cbn; lia. Qed.
Theorem fact_guard_typed b h : In ([],h) (C.clauses b) ->
  Typed ε (clause_guard b ([],h))
    (D.guard_at R.clause_at (CR.quoted b) (R.fact (CR.quote_atom h))).
Proof. exact (clause_guard_typed b ([],h) (fact_bounded h)). Qed.
Theorem unary_guard_typed b p h : In ([p],h) (C.clauses b) ->
  Typed ε (clause_guard b ([p],h))
    (D.guard_at R.clause_at (CR.quoted b) (R.unary (CR.quote_atom p) (CR.quote_atom h))).
Proof. exact (clause_guard_typed b ([p],h) (unary_bounded p h)). Qed.
Theorem binary_guard_typed b p q h : In ([p;q],h) (C.clauses b) ->
  Typed ε (clause_guard b ([p;q],h))
    (D.guard_at R.clause_at (CR.quoted b)
      (R.binary (CR.quote_atom p) (CR.quote_atom q) (CR.quote_atom h))).
Proof. exact (clause_guard_typed b ([p;q],h) (binary_bounded p q h)). Qed.
Theorem raw_root_guard_typed b q answer : In q (codes b) ->
  Typed ε (clause_guard b (C.raw_bridge q answer))
    (D.guard_at R.clause_at (CR.quoted b)
      (R.unary (CR.quote_atom (C.Eval (CC.raw_check_expression q) answer))
        (CR.quote_atom (C.RawQuery q answer)))).
Proof. intro HQ; apply unary_guard_typed,C.raw_bridge_present,HQ. Qed.
Theorem bottom_root_guard_typed b q answer : In q (codes b) ->
  Typed ε (clause_guard b (C.bottom_bridge q answer))
    (D.guard_at R.clause_at (CR.quoted b)
      (R.unary (CR.quote_atom (C.Eval (CC.raw_bottom_expression q) answer))
        (CR.quote_atom (C.BottomQuery q answer)))).
Proof. intro HQ; apply unary_guard_typed,C.bottom_bridge_present,HQ. Qed.

(** The source expression determines the proof tree.  No native acceptance,
    model or output-correctness premise is used to choose its constructors. *)
Fixpoint expression_proof (b : nat) (e : CC.Expr) : closed_term :=
  match e with
  | CC.Truth v =>
      G.node0_at (CR.quoted b) (CR.quote_atom (C.Eval e v))
        (clause_guard b ([],C.Eval e v))
  | CC.Compare x y =>
      G.node0_at (CR.quoted b) (CR.quote_atom (C.Eval e (CC.code_eqb x y)))
        (clause_guard b ([],C.Eval e (CC.code_eqb x y)))
  | CC.Both x y =>
      G.node2_at (CR.quoted b)
        (CR.quote_atom (C.Eval x (CC.eval x)))
        (CR.quote_atom (C.Eval y (CC.eval y)))
        (CR.quote_atom (C.Eval e (CC.eval e)))
        (clause_guard b (C.both_clause x y (CC.eval x) (CC.eval y)))
        (expression_proof b x) (expression_proof b y)
  end.
Theorem expression_proof_typed b e :
  incl (C.expression_clauses e) (C.clauses b) ->
  Typed ε (expression_proof b e)
    (G.proof_at (CR.quoted b) (CR.quote_atom (C.Eval e (CC.eval e)))).
Proof.
  induction e as [v|x y|x IHx y IHy]; intro HI; cbn [expression_proof CC.eval].
  - apply G.node0_at_typed; [apply CR.quoted_typed|apply CR.quote_atom_typed|].
    apply fact_guard_typed,HI; cbn [C.expression_clauses C.local_clauses In]; now left.
  - apply G.node0_at_typed; [apply CR.quoted_typed|apply CR.quote_atom_typed|].
    apply fact_guard_typed,HI; cbn [C.expression_clauses C.local_clauses In]; now left.
  - apply G.node2_at_typed; try apply CR.quoted_typed; try apply CR.quote_atom_typed.
    + apply binary_guard_typed,HI; apply in_or_app; left; apply C.both_clause_present.
    + apply IHx; intros c HC; apply HI; apply in_or_app; right; apply in_or_app; now left.
    + apply IHy; intros c HC; apply HI; apply in_or_app; right; apply in_or_app; now right.
Qed.
Definition raw_proof b q :=
  G.node1_at (CR.quoted b)
    (CR.quote_atom (C.Eval (CC.raw_check_expression q) (raw_check q)))
    (CR.quote_atom (C.RawQuery q (raw_check q)))
    (clause_guard b (C.raw_bridge q (raw_check q)))
    (expression_proof b (CC.raw_check_expression q)).
Definition bottom_proof b q :=
  G.node1_at (CR.quoted b)
    (CR.quote_atom (C.Eval (CC.raw_bottom_expression q) (raw_bottom_check q)))
    (CR.quote_atom (C.BottomQuery q (raw_bottom_check q)))
    (clause_guard b (C.bottom_bridge q (raw_bottom_check q)))
    (expression_proof b (CC.raw_bottom_expression q)).
Theorem raw_proof_typed b q : In q (codes b) ->
  Typed ε (raw_proof b q)
    (G.proof_at (CR.quoted b) (CR.quote_atom (C.RawQuery q (raw_check q)))).
Proof.
  intro HQ; apply G.node1_at_typed; try apply CR.quoted_typed; try apply CR.quote_atom_typed.
  - apply raw_root_guard_typed,HQ.
  - rewrite <- CC.eval_raw_check_expression.
    apply expression_proof_typed,C.raw_expression_included,HQ.
Qed.
Theorem bottom_proof_typed b q : In q (codes b) ->
  Typed ε (bottom_proof b q)
    (G.proof_at (CR.quoted b) (CR.quote_atom (C.BottomQuery q (raw_bottom_check q)))).
Proof.
  intro HQ; apply G.node1_at_typed; try apply CR.quoted_typed; try apply CR.quote_atom_typed.
  - apply bottom_root_guard_typed,HQ.
  - rewrite <- CC.eval_raw_bottom_expression.
    apply expression_proof_typed,C.bottom_expression_included,HQ.
Qed.
Theorem raw_proof_size_typed b q : code_size q <= b ->
  Typed ε (raw_proof b q)
    (G.proof_at (CR.quoted b) (CR.quote_atom (C.RawQuery q (raw_check q)))).
Proof. intro HQ; apply raw_proof_typed,codes_spec,HQ. Qed.
Theorem bottom_proof_size_typed b q : code_size q <= b ->
  Typed ε (bottom_proof b q)
    (G.proof_at (CR.quoted b) (CR.quote_atom (C.BottomQuery q (raw_bottom_check q)))).
Proof. intro HQ; apply bottom_proof_typed,codes_spec,HQ. Qed.
Theorem malformed_raw_typed q : decode_input q = None ->
  Typed ε (raw_proof (code_size q) q)
    (G.proof_at (CR.quoted (code_size q)) (CR.quote_atom (C.RawQuery q false))).
Proof.
  intro HQ; pose proof (raw_proof_size_typed (code_size q) q (le_n _)) as HT.
  unfold raw_check in HT; now rewrite HQ in HT.
Qed.
Theorem malformed_bottom_typed q : decode_certificate q 0 = None ->
  Typed ε (bottom_proof (code_size q) q)
    (G.proof_at (CR.quoted (code_size q)) (CR.quote_atom (C.BottomQuery q false))).
Proof.
  intro HQ; pose proof (bottom_proof_size_typed (code_size q) q (le_n _)) as HT.
  unfold raw_bottom_check in HT; now rewrite HQ in HT.
Qed.

(** Source fidelity concerns syntax, not an unproved reflection of arbitrary
    Church inhabitants.  The source survives as the explicit root endpoint. *)
Theorem raw_proof_injective b d q r : raw_proof b q = raw_proof d r -> q = r.
Proof.
  intro H; apply (f_equal (fun t => CR.app_right (CR.app_left (CR.app_left t)))) in H.
  change (CR.quote_atom (C.RawQuery q (raw_check q)) =
    CR.quote_atom (C.RawQuery r (raw_check r))) in H.
  exact (proj1 (CR.raw_source_injective q r _ _ H)).
Qed.
Theorem bottom_proof_injective b d q r : bottom_proof b q = bottom_proof d r -> q = r.
Proof.
  intro H; apply (f_equal (fun t => CR.app_right (CR.app_left (CR.app_left t)))) in H.
  change (CR.quote_atom (C.BottomQuery q (raw_bottom_check q)) =
    CR.quote_atom (C.BottomQuery r (raw_bottom_check r))) in H.
  exact (proj1 (CR.bottom_source_injective q r _ _ H)).
Qed.
Theorem original_typing_covered {n} (Gamma : Ctx nat n) t A :
  @wf nat RankSorts n Gamma -> Typed Gamma t A ->
  exists c p, NC.context c = Gamma /\ NC.matches p t A /\
    Typed ε (raw_proof (code_size (encode_input c p)) (encode_input c p))
      (G.proof_at (CR.quoted (code_size (encode_input c p)))
        (CR.quote_atom (C.RawQuery (encode_input c p) true))).
Proof.
  intros HW HT; destruct (raw_check_complete Gamma t A HW HT) as [c [p [HG [HM HC]]]].
  exists c,p; split; [exact HG|split; [exact HM|]].
  pose proof (raw_proof_size_typed (code_size (encode_input c p))
    (encode_input c p) (le_n _)) as HP; now rewrite HC in HP.
Qed.
Theorem original_bottom_covered t : Typed ε t NC.Bottom ->
  exists q, Typed ε (bottom_proof (code_size q) q)
    (G.proof_at (CR.quoted (code_size q)) (CR.quote_atom (C.BottomQuery q true))).
Proof.
  intro HT; destruct (raw_bottom_complete t HT) as [q HQ]; exists q.
  pose proof (bottom_proof_size_typed (code_size q) q (le_n _)) as HP.
  now rewrite HQ in HP.
Qed.

(** Folding a generated tree computes the literal source-directed algebra,
    retaining each selected-clause guard.  This is forward reduction, not
    an extensional/eta or parametricity argument. *)
Fixpoint expression_fold b e (f v : closed_term) : closed_term :=
  match e with
  | CC.Truth a => G.NB.apply_spine f
      [CR.quote_atom (C.Eval e a); clause_guard b ([],C.Eval e a)]
  | CC.Compare x y => G.NB.apply_spine f
      [CR.quote_atom (C.Eval e (CC.code_eqb x y));
       clause_guard b ([],C.Eval e (CC.code_eqb x y))]
  | CC.Both x y => G.NB.apply_spine v
      [CR.quote_atom (C.Eval x (CC.eval x));
       CR.quote_atom (C.Eval y (CC.eval y));
       CR.quote_atom (C.Eval e (CC.eval e));
       clause_guard b (C.both_clause x y (CC.eval x) (CC.eval y));
       expression_fold b x f v; expression_fold b y f v]
  end.
Theorem expression_fold_beta b e X f u v :
  reduces_to nat 0 (G.NB.apply_spine (expression_proof b e) [X;f;u;v])
    (expression_fold b e f v).
Proof.
  induction e as [a|x y|x IHx y IHy]; cbn [expression_proof expression_fold].
  - apply G.node0_fold_beta.
  - apply G.node0_fold_beta.
  - eapply rtc_trans; [apply G.node2_fold_beta|].
    cbn [G.NB.apply_spine].
    eapply rtc_trans.
    + apply (@app_cong_l nat (reduces_to nat) _),(@app_cong_r nat (reduces_to nat) _),IHx.
    + apply (@app_cong_r nat (reduces_to nat) _),IHy.
Qed.
Theorem raw_proof_fold_beta b q X f u v :
  reduces_to nat 0 (G.NB.apply_spine (raw_proof b q) [X;f;u;v])
    (G.NB.apply_spine u
      [CR.quote_atom (C.Eval (CC.raw_check_expression q) (raw_check q));
       CR.quote_atom (C.RawQuery q (raw_check q));
       clause_guard b (C.raw_bridge q (raw_check q));
       expression_fold b (CC.raw_check_expression q) f v]).
Proof.
  unfold raw_proof; eapply rtc_trans; [apply G.node1_fold_beta|].
  cbn [G.NB.apply_spine]; apply (@app_cong_r nat (reduces_to nat) _),expression_fold_beta.
Qed.
Theorem bottom_proof_fold_beta b q X f u v :
  reduces_to nat 0 (G.NB.apply_spine (bottom_proof b q) [X;f;u;v])
    (G.NB.apply_spine u
      [CR.quote_atom (C.Eval (CC.raw_bottom_expression q) (raw_bottom_check q));
       CR.quote_atom (C.BottomQuery q (raw_bottom_check q));
       clause_guard b (C.bottom_bridge q (raw_bottom_check q));
       expression_fold b (CC.raw_bottom_expression q) f v]).
Proof.
  unfold bottom_proof; eapply rtc_trans; [apply G.node1_fold_beta|].
  cbn [G.NB.apply_spine]; apply (@app_cong_r nat (reduces_to nat) _),expression_fold_beta.
Qed.

End CheckerProofRealization.
