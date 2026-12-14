(** A reverse-coded tower supplies both the initial proof-code allowance
    and a fixed number of exponentiations at each succeeding reduction. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
 EARelationalSemantics EARelationalModelLaws EARelationalRecurrences
 EANativeInduction EANativeModelLaws EANativeOrder EANativeAddition EANativeDivision
 EANativeCodingSyntax EANativeCodingAlgebra EANativeFieldSemantics EANativeFields EANativeRecoding
 EANativeEvalTactics EANativeTowerSemantics EABoundedReverseInduction
 EAAckermannComprehensionAlgebra EAAckermannNumerals EASumAdditionLaws.
Unset Implicit Arguments.

Fixpoint powers M (levels:nat) (u v:er_carrier M) :=
 match levels with
 | 0 => er_equality M u v
 | S k => exists m, powers M k u m /\ er_exponent M m v
 end.

Definition lower_formula := bounded_forall (Var 1)
 (Imp (field_formula (Var 2) (Var 3) (Var 1) (Var 0))
      (le (Var 4) (add (Var 1) (Var 0)))).

Section Budget.
Context (M:ea_rel_structure) (classic:forall P:Prop, ~~P -> P) (HM:er_model M).
Let A := er_model_algebra M HM.
Definition lower c w n i := forall v sum, ean_field M c w i v ->
 er_addition M i v sum -> er_order M n sum.

Lemma lower_def c w n : ean_bounded_definable M (lower c w n).
Proof.
 pose (rho := er_extend M c (er_extend M w (er_extend M n (fun _=>er_default M)))).
 exists lower_formula,rho. split;[reflexivity|]. intro i.
 set (tau:=er_extend M i rho).
 unfold lower_formula. rewrite (enc_bounded_forall_denote M A tau (Var 1) _ c (er_var_eval M A tau 1)).
 assert (body:forall v sum, er_addition M i v sum ->
   (er_formula_denote M (er_extend M v tau)
      (Imp (field_formula (Var 2) (Var 3) (Var 1) (Var 0)) (le (Var 4) (add (Var 1) (Var 0)))) <->
    (ean_field M c w i v -> er_order M n sum))).
 { intros v sum plus. change ((er_formula_denote M (er_extend M v tau)
      (field_formula (Var 2)(Var 3)(Var 1)(Var 0)) -> er_formula_denote M (er_extend M v tau)
      (le (Var 4) (add (Var 1) (Var 0)))) <-> (ean_field M c w i v -> er_order M n sum)).
   rewrite (ean_field_denote M classic A (er_extend M v tau) (Var 2) (Var 3) (Var 1) (Var 0) c w i v
     ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
     (er_le_values M A (er_extend M v tau) (Var 4) (add (Var 1)(Var 0)) n sum
       ltac:(enc_eval A) (er_fn2_eval M _ 0 _ _ i v sum (er_var_eval M A _ 1) (er_var_eval M A _ 0) plus)).
   reflexivity. }
 split.
 - intros all v sum field plus. apply (proj1 (body v sum plus));[apply all; eapply ean_field_bound; eauto|exact field].
 - intros all v _. destruct (er_binary_total M A 0 i v) as [sum plus].
   apply (proj2 (body v sum plus)). intro field. exact (all v sum field plus).
Qed.

Theorem remaining c w n B (edges:ent_tower_edges M c w n B) i base v :
 er_addition M i base n -> ean_field M c w i v -> er_order M base v.
Proof.
 intros gap field. assert (all:forall j, er_order M j n -> lower c w n j).
 { apply (ean_bounded_reverse_induction M classic HM (lower c w n) n).
   - apply lower_def.
   - intros x sum _ plus. exact (proj1(eas_add_bounds M classic HM n x sum plus)).
   - intros j sj leq next sle ih x sum fx plus.
     destruct (edges j sj leq next sle) as (u & v' & _ & _ & fu & fv & exp).
     destruct (er_unary_total M A 0 u) as [su suc].
     destruct (er_binary_total M A 0 sj u) as [a add1].
     pose proof (proj1 (eaa_add_shift M classic HM j sj u su a next suc) add1) as add2.
     pose proof (eaa_trace_edge_values M classic HM c w n B j sj u x edges leq next sle fx fu) as ex.
     apply (ean_order_transitive M classic HM n a sum (ih u a fu add1)).
     apply (proj1(eas_add_order M classic HM j su a x sum add2 plus)).
     exact (ean_exponent_index_successor M classic HM u su x suc ex). }
 destruct (er_binary_total M A 0 i v) as [sum plus].
 apply (proj2(eas_add_order M classic HM i base n v sum gap plus)).
 exact (all i (proj1(eas_add_bounds M classic HM i base n gap)) v sum field plus).
Qed.

Lemma powers_total k : forall x, exists y,powers M k x y.
Proof.
 induction k as [|k ih];intro x;[exists x;apply er_eq_refl,A|].
 destruct(ih x) as [u to_u]. destruct(er_unary_total M A 1 u) as [v exp].
 exists v,u;auto.
Qed.

Lemma powers_order k : forall x y a b, er_order M x y ->
 powers M k x a -> powers M k y b -> er_order M a b.
Proof.
 induction k as [|k ih];intros x y a b xy xa yb.
 - exact(proj1(er_order_proper M A x a y b xa yb) xy).
 - destruct xa as [u [xu ua]]. destruct yb as [v [yv vb]].
   exact(ean_exponent_monotone M classic HM u v a b ua vb (ih x y u v xy xu yv)).
Qed.

Theorem block c w n B (edges:ent_tower_edges M c w n B) k :
 forall lo hi u v, eaa_index_span M k lo hi -> er_order M hi n ->
 ean_field M c w hi u -> ean_field M c w lo v -> powers M k u v.
Proof.
 induction k as [|k ih];intros lo hi u v span bound fu fv.
 - exact (ean_field_unique M classic HM c w hi u v fu
      (enc_field_index M classic HM c w lo hi v span fv)).
 - destruct span as [s [next rest]]. destruct (ean_field_total M classic HM c w s) as [mid [_ fm]].
   pose proof (ean_order_transitive M classic HM s hi n (eaa_index_span_order M classic HM k s hi rest) bound) as sn.
   exists mid. split;[exact (ih s hi u mid rest bound fu fm)|].
   exact (eaa_trace_edge_values M classic HM c w n B lo s mid v edges
      (ean_order_transitive M classic HM lo s n (ean_successor_le M classic HM lo s next) sn) next sn fv fm).
Qed.
End Budget.

Print Assumptions remaining.
Print Assumptions block.
