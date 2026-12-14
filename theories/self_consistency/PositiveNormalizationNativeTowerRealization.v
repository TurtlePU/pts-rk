(** Uniform standard realization of the native joint tower graph.  This
    produces original PTS terms; it is not a native tower-totality theorem. *)
From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith NArith.Nnat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier
 ResourceSourceLiftBinary ResourceSourceLiftBinaryRealization NamedTemplates NamedBeta
 PositiveNormalizationTowerDomain PositiveNormalizationNativeTower.
Import ListNotations.
Module PositiveNormalizationNativeTowerRealization.
Import CommonCodes Core Structural BranchingCarrier.BranchingCarrier
 ResourceSourceLiftBinary.ResourceSourceLiftBinary
 ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization
 PositiveNormalizationNativeTower.PositiveNormalizationNativeTower.

Definition Graph k x y:=app(app(graph k)x)y.
Definition power_apply x y x' hs hp:=NamedBeta.NamedBeta.apply_spine
 (constructor power_step)[x;y;x';hs;hp].
Definition tower_apply h b h' b' hs ht hp:=NamedBeta.NamedBeta.apply_spine
 (constructor tower_step)[h;b;h';b';hs;ht;hp].

Ltac graph_spine :=
 cbn[constructor_args args];
 repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
  [cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update
     NamedTemplates.NamedTemplates.names lookup napps fold_left C Succ];
   rewrite ?lift_closed_zero;reflexivity|
   rewrite ?lift_closed_zero;assumption|]);
 apply NamedBeta.NamedBeta.named_spine_nil.
Ltac graph_result :=
 cbn[conclusion choose result_kind indices NamedTemplates.NamedTemplates.evaluate
  NamedTemplates.NamedTemplates.update napps fold_left Bit Node];
 rewrite ?lift_closed_zero;reflexivity.

Lemma power_application x y x' hs hp:
 Typed ε x carrier ->Typed ε y carrier ->Typed ε x' carrier ->
 Typed ε hs(SuccTerm x x') ->Typed ε hp(Graph power x y) ->
 Typed ε(power_apply x y x' hs hp)(Graph power x'(BitTerm true y)).
Proof.
 intros Hx Hy Hx' Hs Hp;unfold power_apply.
 eapply NamedBeta.NamedBeta.named_spine_application with
  (F:=constructor_type power_step)
  (fields:=constructor_args power_step)(e:=NamedTemplates.NamedTemplates.names [])
  (body:=conclusion(NClosed(graph power))(NClosed(graph tower))power_step).
 - graph_spine.
 - apply NamedTemplates.NamedTemplates.close_evaluate.
 - graph_result.
 - apply constructor_typed.
Qed.
Lemma tower_application h b h' b' hs ht hp:
 Typed ε h carrier ->Typed ε b carrier ->Typed ε h' carrier ->Typed ε b' carrier ->
 Typed ε hs(SuccTerm h h') ->Typed ε ht(Graph tower h b) ->
 Typed ε hp(Graph power b b') ->
 Typed ε(tower_apply h b h' b' hs ht hp)(Graph tower h' b').
Proof.
 intros Hh Hb Hh' Hb' Hs Ht Hp;unfold tower_apply.
 eapply NamedBeta.NamedBeta.named_spine_application with
  (F:=constructor_type tower_step)
  (fields:=constructor_args tower_step)(e:=NamedTemplates.NamedTemplates.names [])
  (body:=conclusion(NClosed(graph power))(NClosed(graph tower))tower_step).
 - graph_spine.
 - apply NamedTemplates.NamedTemplates.close_evaluate.
 - graph_result.
 - apply constructor_typed.
Qed.

Lemma encode_double n:0<n ->
 encode_nat(2*n)=Pair(Atom PEven)(encode_nat n).
Proof.
 intro H;unfold encode_nat;rewrite Nat2N.inj_mul.
 destruct(N.of_nat n)as[|p]eqn:E.
 - assert(n=0)by(apply Nat2N.inj;exact E);lia.
 - reflexivity.
Qed.
Definition qnat n:=quote(encode_nat n).
Lemma qnat_typed n:Typed ε(qnat n)carrier.
Proof. apply quote_typed. Qed.
Lemma qnat_double n:0<n ->qnat(2*n)=BitTerm true(qnat n).
Proof. intro H;unfold qnat;rewrite encode_double by exact H;reflexivity. Qed.
Fixpoint power_witness n:closed_term:=match n with
 |0=>constructor power_zero
 |S n=>power_apply(qnat n)(qnat(2^n))(qnat(S n))
   (natural_successor_witness n)(power_witness n)
 end.
Theorem power_witness_typed n:Typed ε(power_witness n)(Graph power(qnat n)(qnat(2^n))).
Proof.
 induction n as[|n IH];cbn[power_witness].
 - exact(constructor_typed power_zero).
 - rewrite Nat.pow_succ_r',qnat_double by(pose proof(Nat.pow_nonzero 2 n ltac:(lia));lia).
   change(Typed ε(power_apply(qnat n)(qnat(2^n))(qnat(S n))
    (natural_successor_witness n)(power_witness n))
    (Graph power(qnat(S n))(BitTerm true(qnat(2^n))))).
   apply power_application;auto using qnat_typed,natural_successor_witness_typed.
Qed.
Fixpoint tower_witness h:closed_term:=match h with
 |0=>constructor tower_zero
 |S h=>tower_apply(qnat h)(qnat(Bounds.tower h 2))(qnat(S h))(qnat(2^(Bounds.tower h 2)))
   (natural_successor_witness h)(tower_witness h)(power_witness(Bounds.tower h 2))
 end.
Theorem tower_witness_typed h:Typed ε(tower_witness h)(Graph tower(qnat h)(qnat(Bounds.tower h 2))).
Proof.
 induction h as[|h IH];cbn[tower_witness Bounds.tower].
 - exact(constructor_typed tower_zero).
 - apply tower_application;auto using qnat_typed,natural_successor_witness_typed,power_witness_typed.
Qed.
Theorem trace_realization h b xs:
 PositiveNormalizationTowerDomain.PositiveNormalizationTowerDomain.trace h b xs ->
 Typed ε(tower_witness h)(Graph tower(qnat h)(qnat b)).
Proof.
 intro H;rewrite(PositiveNormalizationTowerDomain.PositiveNormalizationTowerDomain.trace_value h b xs H).
 apply tower_witness_typed.
Qed.
End PositiveNormalizationNativeTowerRealization.
Print Assumptions PositiveNormalizationNativeTowerRealization.power_application.
Print Assumptions PositiveNormalizationNativeTowerRealization.tower_application.
Print Assumptions PositiveNormalizationNativeTowerRealization.power_witness_typed.
Print Assumptions PositiveNormalizationNativeTowerRealization.tower_witness_typed.
Print Assumptions PositiveNormalizationNativeTowerRealization.trace_realization.
