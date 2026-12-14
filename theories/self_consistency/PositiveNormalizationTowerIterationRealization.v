(** Literal beta laws and uniform standard counts for the native iterator.
    Counts are proved by external induction; arbitrary native graph witnesses
    already yield typed iterations without an external validity premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
 DirectRStructural DirectREval.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import BranchingCarrier ResourceSourceLiftBinary
 ResourceSourceLiftBinaryRealization NamedTemplates NamedBeta NamedOpenBeta
 PositiveNormalizationNativeTower PositiveNormalizationNativeTowerRealization
 PositiveNormalizationNativeTowerIteration.
Import ListNotations.
Module PositiveNormalizationTowerIterationRealization.
Import CommonCodes Core Structural BranchingCarrier.BranchingCarrier
 ResourceSourceLiftBinary.ResourceSourceLiftBinary
 ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization
 PositiveNormalizationNativeTower.PositiveNormalizationNativeTower
 PositiveNormalizationNativeTowerRealization.PositiveNormalizationNativeTowerRealization
 PositiveNormalizationNativeTowerIteration.PositiveNormalizationNativeTowerIteration
 NamedOpenBeta.NamedOpenBeta.

Definition Iter k X f x y w v:=NamedBeta.NamedBeta.apply_spine(iteration k)[X;f;x;y;w;v].
Theorem iteration_application k X f x y w v:
 Typed ε X(𝓤 7) ->Typed ε f(Arrow X X) ->Typed ε x carrier ->Typed ε y carrier ->
 Typed ε w(Graph k x y) ->Typed ε v X ->Typed ε(Iter k X f x y w v)X.
Proof.
 intros HX Hf Hx Hy Hw Hv;unfold Iter.
 eapply NamedBeta.NamedBeta.named_spine_application with
  (F:=iteration_type k)(fields:=iteration_args k)
  (e:=NamedTemplates.NamedTemplates.names [])(body:=NVar 900).
 - unfold iteration_args;
   repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
    [cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update
      NamedTemplates.NamedTemplates.names lookup napps fold_left C];
     rewrite ?lift_closed_zero;reflexivity|
     rewrite ?lift_closed_zero;assumption|]);
   apply NamedBeta.NamedBeta.named_spine_nil.
 - apply NamedTemplates.NamedTemplates.close_evaluate.
 - reflexivity.
 - apply iteration_typed.
Qed.

Definition niter k x y w v:=napps(NClosed(iteration k))[NVar 0;NVar 1;x;y;w;v].
Definition schema_names r:=match r with
 |power_zero|tower_zero=>[0;1;2]
 |power_step=>[0;1;2;3;4;5;6;7]
 |tower_step=>[0;1;2;3;4;5;6;7;8;9]
 end.
Definition schema_left r:=match r with
 |power_zero=>niter power Zero One(NClosed(constructor power_zero))(NVar 2)
 |power_step=>niter power(NVar 5)(Bit true(NVar 4))
   (napps(NClosed(constructor power_step))(map NVar[3;4;5;6;7]))(NVar 2)
 |tower_zero=>niter tower Zero(Bit true One)(NClosed(constructor tower_zero))(NVar 2)
 |tower_step=>niter tower(NVar 5)(NVar 8)
   (napps(NClosed(constructor tower_step))(map NVar[3;4;5;8;6;9;7]))(NVar 2)
 end.
Definition schema_right r:=match r with
 |power_zero=>NApp(NVar 1)(NVar 2)
 |power_step=>niter power(NVar 3)(NVar 4)(NVar 7)
   (niter power(NVar 3)(NVar 4)(NVar 7)(NVar 2))
 |tower_zero=>NApp(NVar 1)(NApp(NVar 1)(NVar 2))
 |tower_step=>niter power(NVar 4)(NVar 8)(NVar 7)(NVar 2)
 end.
Definition left r:=scoped(schema_left r)(schema_names r)(ltac:(destruct r;reflexivity)).
Definition right r:=scoped(schema_right r)(schema_names r)(ltac:(destruct r;reflexivity)).
Theorem constructor_beta r:left r =ᵝ right r.
Proof. destruct r;apply(RkEval.convert_equal_sound 32768);vm_compute;reflexivity. Qed.

Ltac schema_evaluation:=
 cbn[schema_left schema_right schema_names niter NamedTemplates.NamedTemplates.evaluate
  valuation lookup values fin_match napps fold_left map Zero One Bit Node];
 rewrite ?lift_closed_zero;reflexivity.
Lemma power_zero_beta X f v:
 Iter power X f(qnat 0)(qnat 1)(constructor power_zero)v =ᵝ app f v.
Proof.
 eapply(schema_beta (schema_left power_zero)(schema_right power_zero)
  (schema_names power_zero) eq_refl eq_refl (values[X;f;v]));
 [exact(constructor_beta power_zero)|schema_evaluation|schema_evaluation].
Qed.
Lemma power_step_beta X f x y x' hs hp v:
 Iter power X f x'(BitTerm true y)(power_apply x y x' hs hp)v =ᵝ
 Iter power X f x y hp(Iter power X f x y hp v).
Proof.
 eapply(schema_beta (schema_left power_step)(schema_right power_step)
  (schema_names power_step) eq_refl eq_refl (values[X;f;v;x;y;x';hs;hp]));
 [exact(constructor_beta power_step)|schema_evaluation|schema_evaluation].
Qed.
Lemma tower_zero_beta X f v:
 Iter tower X f(qnat 0)(qnat 2)(constructor tower_zero)v =ᵝ app f(app f v).
Proof.
 eapply(schema_beta (schema_left tower_zero)(schema_right tower_zero)
  (schema_names tower_zero) eq_refl eq_refl (values[X;f;v]));
 [exact(constructor_beta tower_zero)|schema_evaluation|schema_evaluation].
Qed.
Lemma tower_step_beta X f h b h' b' hs ht hp v:
 Iter tower X f h' b'(tower_apply h b h' b' hs ht hp)v =ᵝ
 Iter power X f b b' hp v.
Proof.
 eapply(schema_beta (schema_left tower_step)(schema_right tower_step)
  (schema_names tower_step) eq_refl eq_refl (values[X;f;v;h;b;h';hs;hp;b';ht]));
 [exact(constructor_beta tower_step)|schema_evaluation|schema_evaluation].
Qed.

Fixpoint repeat_action(f v:closed_term)n:=match n with
 |0=>v|S n=>app f(repeat_action f v n) end.
Lemma repeat_action_add f v m n:
 repeat_action f(repeat_action f v n)m=repeat_action f v(m+n).
Proof. induction m;cbn[repeat_action Nat.add];[reflexivity|now rewrite IHm]. Qed.
Lemma iteration_congruent k X f x y w v v':v =ᵝ v' ->
 Iter k X f x y w v =ᵝ Iter k X f x y w v'.
Proof. intro H;apply beta_app;[reflexivity|exact H]. Qed.
Theorem power_iteration_count n X f v:
 Iter power X f(qnat n)(qnat(2^n))(power_witness n)v =ᵝ repeat_action f v(2^n).
Proof.
 revert v;induction n as[|n IH];intro v;cbn[power_witness].
 - apply power_zero_beta.
 - rewrite Nat.pow_succ_r',qnat_double by(pose proof(Nat.pow_nonzero 2 n ltac:(lia));lia).
   transitivity(Iter power X f(qnat n)(qnat(2^n))(power_witness n)
    (Iter power X f(qnat n)(qnat(2^n))(power_witness n)v));[apply power_step_beta|].
   transitivity(Iter power X f(qnat n)(qnat(2^n))(power_witness n)
    (repeat_action f v(2^n)));[apply iteration_congruent,IH|].
   transitivity(repeat_action f(repeat_action f v(2^n))(2^n));[apply IH|].
   rewrite repeat_action_add;replace(2*2^n)with(2^n+2^n)by lia;reflexivity.
Qed.
Theorem tower_iteration_count h X f v:
 Iter tower X f(qnat h)(qnat(Bounds.tower h 2))(tower_witness h)v =ᵝ
 repeat_action f v(Bounds.tower h 2).
Proof.
 destruct h as[|h];cbn[tower_witness Bounds.tower].
 - apply tower_zero_beta.
 - transitivity(Iter power X f(qnat(Bounds.tower h 2))(qnat(2^(Bounds.tower h 2)))
    (power_witness(Bounds.tower h 2))v);[apply tower_step_beta|apply power_iteration_count].
Qed.
(** A fixed finite allowance can be prepended without changing the supplied
    tower or D. This is a uniform finite syntax construction, not a native
    all-number recursion or a cost analysis of an instantiated machine. *)
Lemma repeat_action_typed X f v k:Typed ε f(Arrow X X) ->Typed ε v X ->
 Typed ε(repeat_action f v k)X.
Proof.
 intros Hf Hv;induction k;cbn[repeat_action];[exact Hv|].
 eapply arrow_application;[exact Hf|exact IHk].
Qed.
Theorem padded_iteration_typed k X f x y w v allowance:
 Typed ε X(𝓤 7) ->Typed ε f(Arrow X X) ->Typed ε x carrier ->Typed ε y carrier ->
 Typed ε w(Graph k x y) ->Typed ε v X ->
 Typed ε(Iter k X f x y w(repeat_action f v allowance))X.
Proof. intros;apply iteration_application;auto using repeat_action_typed. Qed.
Theorem padded_tower_iteration_count h allowance X f v:
 Iter tower X f(qnat h)(qnat(Bounds.tower h 2))(tower_witness h)
 (repeat_action f v allowance) =ᵝ repeat_action f v(Bounds.tower h 2+allowance).
Proof.
 transitivity(repeat_action f(repeat_action f v allowance)(Bounds.tower h 2));
 [apply tower_iteration_count|rewrite repeat_action_add;reflexivity].
Qed.
End PositiveNormalizationTowerIterationRealization.
Print Assumptions PositiveNormalizationTowerIterationRealization.iteration_application.
Print Assumptions PositiveNormalizationTowerIterationRealization.constructor_beta.
Print Assumptions PositiveNormalizationTowerIterationRealization.power_iteration_count.
Print Assumptions PositiveNormalizationTowerIterationRealization.tower_iteration_count.
Print Assumptions PositiveNormalizationTowerIterationRealization.padded_iteration_typed.
Print Assumptions PositiveNormalizationTowerIterationRealization.padded_tower_iteration_count.
