From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Judgment Checker RAMScope RAMCode RAMTree RAMLinear
 ClosedTarget CompactViews CompactMachine ParallelJudgments.
Import ListNotations.

(** Open declarations contribute their own rank demand. A later variable
    borrows the earlier erasure independently of whether that demand passed. *)
Record telescope:=Telescope { height:nat; local:bank; checks:list ParallelJudgments.request }.
Fixpoint plan_decls ds:=match ds with vacant=>Telescope 0 blank_bank []
  |add prev c=>let g:=plan_decls prev in let d:=plan_code c (height g) (local g) blank_bank in
    Telescope (S (height g)) (store (local g) (height g) (erasure d))
      (wants_rank (classifier d)::obligations d++checks g) end.
Definition demands q:=let g:=plan_decls (RAMCode.declarations q) in let p:=plan_code (RAMCode.proof q) (height g) (local g) blank_bank in
  wants_type (classifier p) inline_field (RAMCode.target q)::obligations p++checks g.
Lemma context_agreement ds : let r:=out (build_scope ds) in let g:=plan_decls ds in
  depth r=height g /\ bindings r=local g /\ healthy r=forallb bit_of (checks g).
Proof.
  induction ds as [|ds IH c];[repeat split;reflexivity|];cbn [build_scope sequence pure out plan_decls height local checks depth bindings healthy].
  destruct IH as [A [B C]];rewrite A,B,C,independent_checks,plan_erase,projected_answer;cbn [forallb bit_of];rewrite forallb_app.
  cbn [bit_of];rewrite rank_shape;repeat split;destruct (forallb bit_of (checks (plan_decls ds))),
    (forallb bit_of (obligations _));cbn [demand_rank];try reflexivity;destruct (demand_rank (materialize (classifier _)));reflexivity.
Qed.
Theorem tree_independence q : out (decide q)=forallb bit_of (demands q).
Proof.
  destruct (context_agreement (RAMCode.declarations q)) as [A [B C]];
    unfold decide,demands;cbn [sequence pure out];rewrite A,B,C,independent_checks,projected_answer,compare_output.
  cbn [forallb bit_of];rewrite forallb_app;destruct (forallb bit_of (checks _)),(forallb bit_of (obligations _)),
    (demand_value (materialize (classifier _)) (RAMCode.target q));reflexivity.
Qed.
Definition rank_and_literal rs:=rank_total rs+literal_total rs.
Lemma nodes_bounded c:proof_nodes c<=length_code c.
Proof. induction c;cbn [proof_nodes length_code];lia. Qed.
Lemma context_weight ds:rank_and_literal (checks (plan_decls ds))<=4*decl_words ds.
Proof.
  induction ds as [|ds IH c];[cbn;lia|];cbn [plan_decls checks decl_words].
  set (g:=plan_decls ds) in *;set (p:=plan_code c (height g) (local g) blank_bank).
  unfold rank_and_literal in *;change (mass (classifier p)+rank_total (obligations p++checks g)+
    (0+literal_total (obligations p++checks g))<=4*S (decl_words ds+length_code c)).
  rewrite rank_total_app,literal_app;pose proof (product_forest_budget c (height g) (local g) blank_bank);
   pose proof (literal_budget c (height g) (local g) blank_bank);cbv zeta in H;fold p in H,H0;pose proof (nodes_bounded c);lia.
Qed.
Theorem tree_workload q:rank_and_literal (demands q)<=4*query_words q.
Proof.
  unfold demands;set (g:=plan_decls (RAMCode.declarations q));set (p:=plan_code _ _ _ _).
  change (mass (classifier p)+rank_total (obligations p++checks g)+(size (RAMCode.target q)+literal_total (obligations p++checks g))<=4*query_words q).
  rewrite rank_total_app,literal_app;pose proof (context_weight (RAMCode.declarations q));
    pose proof (product_forest_budget (RAMCode.proof q) (height g) (local g) blank_bank);
    pose proof (literal_budget (RAMCode.proof q) (height g) (local g) blank_bank);pose proof (nodes_bounded (RAMCode.proof q));
    cbv zeta in H0;fold g in H;fold p in H0,H1;unfold query_words,rank_and_literal in *;lia.
Qed.
Definition check xs:=match RAMScope.decode xs with None=>false|Some q=>forallb bit_of (demands (local_claim q)) end.
Theorem tree_decision xs : check xs=true <->exists n (G:context n) e T,RAMScope.represents xs (sequent G e T) /\ Judgment.judgment G e T.
Proof.
  rewrite <-raw_tree_checker;unfold check,RAMScope.accepts;destruct (RAMScope.decode xs) as [[n D e T]|];[|reflexivity].
  rewrite <-tree_independence,decision_exact,verify_spec,Views.check_tree_spec;reflexivity.
Qed.
