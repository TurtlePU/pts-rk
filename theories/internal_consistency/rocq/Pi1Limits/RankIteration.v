(** Local rank reduction iterated at an internal rank.  The induction formula
    bounds the proof code by the corresponding field of one tower trace. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
 EARelationalSemantics EARelationalModelLaws EARelationalRecurrences
 EANativeInduction EANativeModelLaws EANativeOrder EANativeDivision EANativeCodingSyntax
 EANativeEvalTactics EANativeFieldSemantics EANativeFields EANativeTowerSemantics
 EANativeTowerBounds EABoundedReverseInduction EAAckermannNumerals
 EASumAdditionLaws EASumMultiplicationLaws.
From Pi1Limits Require RankBudget.
Unset Implicit Arguments.

Definition row M check rho rank proof :=
 er_formula_denote M (er_extend M proof (er_extend M rank rho)) check.
Definition slots i := match i with 0=>0 | 1=>2 | S(S p)=>S(S(S(S(S(S p))))) end.
Definition invariant check := bounded_exists (Var 1)
 (And (field_formula (Var 2)(Var 3)(mul (Var 4)(Var 1))(Var 0))
      (bounded_exists (Var 0)(ren slots check))).

Lemma bounded_invariant check : delta0b TEA check=true -> delta0b TEA(invariant check)=true.
Proof.
 intros [wf bd]%delta0b_correct. apply delta0b_correct;split.
 - unfold invariant,bounded_exists,And;cbn [formula_wf].
   now rewrite formula_wf_ren,wf.
 - apply bounded_exists_bounded,arithmetic_bounded_and;[apply field_formula_bounded|].
   now apply bounded_exists_bounded,bounded_ren.
Qed.

Definition affordable M check rho c w k i := exists j u proof,
 er_multiplication M k i j /\ ean_field M c w j u /\ er_order M proof u /\ row M check rho i proof.

Section Iteration.
Context (M:ea_rel_structure) (classic:forall P:Prop, ~~P -> P) (HM:er_model M).
Let A:=er_model_algebra M HM.
Variables (check:formula) (rho:nat->er_carrier M).
Hypothesis bounded_check:delta0b TEA check=true.

Lemma definable c w k : ean_bounded_definable M (affordable M check rho c w k).
Proof.
 pose (params:=er_extend M c (er_extend M w (er_extend M k rho))).
 exists (invariant check),params;split;[now apply bounded_invariant|].
 intro i. set (tau:=er_extend M i params).
 destruct (er_binary_total M A 1 k i) as [j prod].
 unfold invariant. rewrite (enc_bounded_exists_denote M classic A tau (Var 1) _ c (er_var_eval M A tau 1)).
 assert (test:forall u,
  er_formula_denote M (er_extend M u tau)
   (And (field_formula (Var 2)(Var 3)(mul (Var 4)(Var 1))(Var 0))
      (bounded_exists (Var 0)(ren slots check))) <->
  (ean_field M c w j u /\ exists p, er_order M p u /\ row M check rho i p)).
 { intro u. set (t:=er_extend M u tau).
   rewrite (er_and_denote M classic),
    (ean_field_denote M classic A t (Var 2)(Var 3)(mul (Var 4)(Var 1))(Var 0) c w j u
     (er_var_eval M A t 2) (er_var_eval M A t 3)
     (er_fn2_eval M t 1 _ _ k i j (er_var_eval M A t 4)(er_var_eval M A t 1) prod)
     (er_var_eval M A t 0)),
    (enc_bounded_exists_denote M classic A t (Var 0) _ u (er_var_eval M A t 0)).
   assert (read:forall p, er_formula_denote M (er_extend M p t)(ren slots check) <->
      row M check rho i p).
   { intro p. unfold row. rewrite (er_formula_denote_ren M A).
     apply er_formula_valuation_proper;[exact A|]. intros [|[|a]];apply er_eq_refl,A. }
   split; intros [f [p [fit hp]]]; split;try exact f;exists p;split;try exact fit;
     [apply (proj1(read p))|apply (proj2(read p))];exact hp. }
 split.
 - intros [u [_ data]]. apply (proj1(test u)) in data as [f [p [small hp]]].
   exists j,u,p;auto.
 - intros (j' & u & p & prod' & f & fit & hp).
   assert (eqj:er_equality M j' j) by (exact (er_binary_unique M A 1 k i j' j prod' prod)).
   pose proof (proj1(ean_field_proper M classic A c c w w j' j u u
      (er_eq_refl M A c)(er_eq_refl M A w) eqj (er_eq_refl M A u)) f) as fj.
   exists u;split;[exact (ean_field_bound M classic HM c w j u fj)|].
   apply (proj2(test u));split;[exact fj|]. exists p;auto.
Qed.

Definition one_rank stride := forall i si p u v, er_successor M i si ->
 row M check rho si p -> er_order M p u -> RankBudget.powers M stride u v ->
 exists q, er_order M q v /\ row M check rho i q.

(** Equivalent formulation with the cost evaluated on the actual input
    proof, independent of the tower used later for iteration. *)
Lemma local_cost stride : one_rank stride <->
 forall i si p v, er_successor M i si -> row M check rho si p ->
 RankBudget.powers M stride p v -> exists q, er_order M q v /\ row M check rho i q.
Proof.
 split.
 - intros step i si p v next seen powers. exact(step i si p p v next seen
       (ean_order_reflexive M classic HM p) powers).
 - intros step i si p u v next seen fit powers.
   destruct(RankBudget.powers_total M HM stride p) as [actual bound].
   destruct(step i si p actual next seen bound) as [q [fee done]].
   exists q;split;[|exact done]. exact(ean_order_transitive M classic HM q actual v fee
     (RankBudget.powers_order M classic HM stride p u actual v fit bound powers)).
Qed.

Theorem descend stride k rank j n top z (digit:eaa_index_value M stride k)
 (index:er_multiplication M k rank j) (jn:er_order M j n)
 (tower:ent_bounded_tower M n top) (zero:er_zero M z)
 (entry:forall c, ent_tower_edges M c top n top ->
     exists u p, ean_field M c top j u /\ er_order M p u /\ row M check rho rank p)
 (reduce:one_rank stride) :
 exists q, er_order M q top /\ row M check rho z q.
Proof.
 destruct tower as (c & trace & z0 & hz0 & head).
 destruct trace as (zz & sn & _ & _ & _ & _ & _ & edges).
 pose (P:=affordable M check rho c top k).
 assert (walk:forall i, er_order M i rank -> P i).
 { apply (ean_bounded_reverse_induction M classic HM P rank).
   - apply definable.
   - destruct(entry c edges) as (u & p & field & fee & proof). exists j,u,p;auto.
   - intros i si ile si_next si_le (sj & u & prev & nextprod & fu & fit & seen).
     destruct (proj1(eas_mul_successor M A (ean_model_base_laws M classic HM) k i si sj si_next)
       nextprod) as (nowj & curprod & advance).
     pose proof (eas_mul_monotone M classic HM si rank k sj j si_le
        (proj1(eas_mul_commutative M classic HM k si sj) nextprod)
        (proj1(eas_mul_commutative M classic HM k rank j) index)) as ij.
     destruct (ean_field_total M classic HM c top nowj) as [v [_ fv]].
     pose proof (RankBudget.block M classic HM c top n top edges stride nowj sj u v
        (eaa_index_span_add M classic HM stride k nowj sj digit advance)
        (ean_order_transitive M classic HM sj j n ij jn)
        fu fv) as budget.
     destruct (reduce i si prev u v si_next seen fit budget) as [next [paid step]].
     exists nowj,v,next;auto. }
 destruct (walk z (ean_zero_le M classic HM z rank zero)) as (j0 & u & q & prod & fu & fit & seen).
 pose proof (proj1(er_mul_zero_iff M A (ean_model_base_laws M classic HM) k z j0 zero) prod) as zeroj.
 exists q;split;[|exact seen]. apply (ean_order_transitive M classic HM q u top fit).
 exact (ent_edges_field_bound M classic HM c top n top z0 top hz0 head edges j0 u
   (ean_zero_le M classic HM j0 n zeroj) fu).
Qed.
Theorem normalize stride k rank p j need n top z (digit:eaa_index_value M stride k)
 (index:er_multiplication M k rank j) (height:er_addition M j p need) (room:er_order M need n)
 (tower:ent_bounded_tower M n top) (zero:er_zero M z)
 (start:row M check rho rank p) (reduce:one_rank stride) :
 exists q, er_order M q top /\ row M check rho z q.
Proof.
 pose proof (ean_order_transitive M classic HM j need n (proj1(eas_add_bounds M classic HM j p need height)) room) as jn.
 apply (descend stride k rank j n top z digit index jn tower zero);[|exact reduce].
 intros c edges. destruct(ean_field_total M classic HM c top j) as [u [_ fu]].
 exists u,p;split;[exact fu|];split;[|exact start].
 destruct(ean_add_interval M classic HM j n jn) as [base gap].
 exact(ean_order_transitive M classic HM p base u
   (proj2(eas_add_order M classic HM j p need base n height gap) room)
   (RankBudget.remaining M classic HM c top n top edges j base u gap fu)).
Qed.
End Iteration.

Print Assumptions bounded_invariant.
Print Assumptions normalize.
