(** The functional R rules in the canonical arithmetic of each EA model. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia Setoid Ring.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Pi1Reflection Require DiagramMatrix GuardedDiagram.
From FiniteReflection Require Reading.
From Pi1Limits Require Export FiniteCostReadEA.
From Pi1Limits Require FirstOrderModel.
Import FirstOrder FunctionalSyntax ListNotations.
Open Scope pack_scope.
Unset Implicit Arguments.

Definition reading g p:=DiagramMatrix.fm no_vars(Reading.close g p).

Section Arithmetic.
Context {M:ea_rel_structure}(classic:h_classical)(hm:er_model M).
Local Abbreviation E:=(@expr M).
Local Abbreviation model:=(arithmetic(M:=M)).
Local Abbreviation holds:=(FirstOrderModel.formula_at model).
Add Ring reading_semiring : (semiring classic hm).

Lemma congruent:FirstOrderModel.congruence model.
Proof.
 constructor;cbn [arithmetic FirstOrderModel.same FirstOrderModel.leq
    FirstOrderModel.next FirstOrderModel.plus FirstOrderModel.times].
 - reflexivity.
 - intros x y eq;now symmetry.
 - intros x y z xy yz;now transitivity y.
 - intros x y eq;now apply unary_proper.
 - intros a b c d ab cd;now apply plus_proper.
 - intros a b c d ab cd;now apply times_proper.
 - intros a b c d ab cd;now apply below_proper.
Qed.

Lemma numeral_sum m k: @number M m+number k==number(m+k).
Proof.
 induction m as [|m ih];[cbn;ring|].
 change(unary 0%nat(@number M m)+number k==unary 0%nat(number(m+k))).
 rewrite !(succ_plus hm);setoid_rewrite <-ih;ring.
Qed.
Lemma numeral_product m k: @number M m*number k==number(m*k).
Proof.
 induction m as [|m ih];[cbn;ring|].
 change(unary 0%nat(@number M m)*number k==number(k+m*k)).
 rewrite(succ_plus hm);setoid_rewrite <-numeral_sum;setoid_rewrite <-ih;ring.
Qed.
Lemma initial_segment (x:E) k:x<=number k -> exists i,(i<=k)%nat /\ x==number i.
Proof.
 induction k as [|k ih];intro small.
 - exists O;split;[lia|apply(antisym classic hm);[exact small|apply zero_le;assumption]].
 - destruct(upto classic hm x(number k)small)as [lo|last].
   + destruct(ih lo)as [i [fit eq]];exists i;split;[lia|exact eq].
   + exists(S k);auto.
Qed.
Lemma disjoin {n}(v:Fin n->E)xs p (seen:In p xs)(yes:holds v p):holds v(flat_disjunction xs).
Proof.
 induction xs as [|a rest ih];[contradiction|].
 cbn [flat_disjunction fold_right neg FirstOrderModel.formula_at];destruct seen as [<-|inside];tauto.
Qed.
Theorem schemes n p (rule:@axiom n p) v:holds v p.
Proof.
 destruct rule.
 - cbn [FirstOrderModel.formula_at FirstOrderModel.term_at];rewrite !numeral_value;apply numeral_sum.
 - cbn [FirstOrderModel.formula_at FirstOrderModel.term_at];rewrite !numeral_value;apply numeral_product.
 - cbn [neg FirstOrderModel.formula_at];rewrite !numeral_value;intros eq;apply H,(number_injective classic hm),eq.
 - intros x bound;change(x<=FirstOrderModel.term_at model(FirstOrderModel.extend model v x)(numeral k))in bound.
   rewrite numeral_value in bound;destruct(initial_segment x k bound)as [i [fit eq]].
   eapply disjoin with(p:=equal(variable fzero)(numeral i)).
   + apply in_map_iff;exists i;split;[reflexivity|apply in_seq;lia].
   + cbn [FirstOrderModel.formula_at FirstOrderModel.term_at];rewrite numeral_value;exact eq.
 - intro x;destruct(le_total classic hm x(number k))as [below|above].
   + eapply disjoin;[left;reflexivity|];cbn [FirstOrderModel.formula_at FirstOrderModel.term_at];rewrite numeral_value;exact below.
   + eapply disjoin;[right;left;reflexivity|];cbn [FirstOrderModel.formula_at FirstOrderModel.term_at];rewrite numeral_value;exact above.
Qed.
Lemma sound g p (pr:@derives 0 [](Reading.close g p)):
 holds empty_env(Reading.close g p).
Proof.
 apply(FirstOrderModel.sound model congruent schemes classic [] _ pr empty_env).
 intros a seen;inversion seen.
Qed.

Lemma matrix_at rho top per data g p (valid:holds empty_env(Reading.close g p)):
 er_formula_denote M (er_extend M data(er_extend M per(er_extend M top rho)))
     (DiagramMatrix.fm slots(DiagramMatrix.body g p)).
Proof.
 set(u:=er_extend M data(er_extend M per(er_extend M top rho))).
 assert(env:aligned(frame(lit top)(lit per)(lit data))slots u).
 { apply(extend_alignment hm);[apply er_eq_refl,er_model_algebra,hm|].
   apply(extend_alignment hm);[apply er_eq_refl,er_model_algebra,hm|].
   apply(extend_alignment hm);[apply er_eq_refl,er_model_algebra,hm|].
   intros i;exact(match i with end). }
 apply(proj2(GuardedDiagram.faithful M classic hm _ _ (DiagramMatrix.body_bound g p) slots u)).
 apply(proj1(agreement hm _ _ _ _ _ env));exact(valid(lit top)(lit per)(lit data)).
Qed.
End Arithmetic.

Theorem embed (classic:h_classical) g p (pr:@derives 0 [](Reading.close g p)):
 Provable TEA(reading g p).
Proof.
 apply(@ea_model_semantic_completeness classic).
 - exact(proj1(FiniteCostReadEA.formed g p)).
 - exact(proj2(FiniteCostReadEA.formed g p)).
 - intros M hm rho top per data;exact(matrix_at classic hm rho top per data g p(sound classic hm g p pr)).
Qed.
Print Assumptions schemes.
Print Assumptions embed.
