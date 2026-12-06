(** Price evaluation of the upper expression itself. Every varying term is an
    application of fixed arithmetic constants, including the observations. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRProofs
 DirectRFoundations DirectRFunctionalTerms.
From Pi1Limits Require Import GroundDegree GroundDegreeShape GroundDegreeStock GroundDegreeArithmetic
 GroundProofArguments GroundBinderLiteral.
From Pi1Limits Require GroundProofAtoms.
Import ListNotations DirectRKernel.Core Structural Codes Foundations.
Unset Implicit Arguments.
Local Abbreviation value := GroundProofAtoms.value.
Section Evaluation.
Context {k:nat}(v:Fin k->nat).
Fixpoint raw (t:FirstOrder.term k):closed_term:=
 match t with FirstOrder.variable i=>numeral(v i)|FirstOrder.zero=>zero
 |FirstOrder.successor x=>dS(raw x)|FirstOrder.addition x y=>dA(raw x)(raw y)
 |FirstOrder.multiplication x y=>dM(raw x)(raw y)end.
Fixpoint observation (t:FirstOrder.term k):closed_term:=
 match t with FirstOrder.variable i=>observed_numeral(v i)|FirstOrder.zero=>g_zero_proof
 |FirstOrder.successor x=>gS(raw x)(observation x)
 |FirstOrder.addition x y=>gA(raw x)(raw y)(observation x)(observation y)
 |FirstOrder.multiplication x y=>gM(raw x)(raw y)(observation x)(observation y)end.
Lemma represented t : FirstOrder.translate_term (digits v)t=raw t.
Proof. induction t;cbn [FirstOrder.translate_term raw];unfold digits in *;rewrite ?IHt,?IHt1,?IHt2,?lift_closed_zero;reflexivity. Qed.
Lemma ready t:Typed ε (raw t)Domain /\Typed ε (observation t)(GAt(raw t)).
Proof.
 induction t;cbn [raw observation];repeat match goal with H:_ /\ _ |- _ =>destruct H end;split;
 eauto 6 using numeral_typed,observed_numeral_typed,zero_typed,observed_zero_typed,
  domain_successor_application,observed_successor_application,domain_addition_application,
  observed_addition_application,domain_multiplication_application,observed_multiplication_application.
Qed.
Definition binary (times:bool) x y gx gy i j l r:=
 let op:=if times then dM else dA in let obs:=if times then gM else gA in
 let u:=numeral i in let w:=numeral j in let gu:=observed_numeral i in let gw:=observed_numeral j in
 let c:=if times then i*j else i+j in
 eT (op x y)(op u w)(numeral c)(obs x y gx gy)(obs u w gu gw)(observed_numeral c)
  ((if times then eMul else eAdd)x u y w gx gu gy gw l r)
  ((if times then Kernel.ground_mul_proof else Kernel.ground_add_proof)i j).
Lemma binary_typed times x y gx gy i j l r
 (tx:Typed ε x Domain)(ty:Typed ε y Domain)(ox:Typed ε gx(GAt x))(oy:Typed ε gy(GAt y))
 (lx:Typed ε l(EqAt x(numeral i)))(ry:Typed ε r(EqAt y(numeral j))):
 Typed ε (binary times x y gx gy i j l r)(EqAt((if times then dM else dA)x y)(numeral(if times then i*j else i+j))).
Proof.
 destruct times;unfold binary;apply equality_transitivity_application;
 first [apply Kernel.ground_mul_typed|apply Kernel.ground_add_typed|
 eauto 6 using domain_multiplication_application,domain_addition_application,numeral_typed,
 observed_multiplication_application,observed_addition_application,observed_numeral_typed,
 FunctionalTerms.multiplication_congruence,addition_congruence_application].
Qed.
Fixpoint witness (t:FirstOrder.term k):closed_term:=
 match t with FirstOrder.variable i=>eR(numeral(v i))(observed_numeral(v i))
 |FirstOrder.zero=>eR zero g_zero_proof
 |FirstOrder.successor x=>eSucc(raw x)(numeral(value v x))(observation x)(observed_numeral(value v x))(witness x)
 |FirstOrder.addition x y=>binary false (raw x)(raw y)(observation x)(observation y)(value v x)(value v y)(witness x)(witness y)
 |FirstOrder.multiplication x y=>binary true (raw x)(raw y)(observation x)(observation y)(value v x)(value v y)(witness x)(witness y)
 end.
Theorem typed t:Typed ε (witness t)(EqAt(raw t)(numeral(value v t))).
Proof.
 induction t;cbn [witness raw value].
 - apply equality_reflexivity_application;auto using numeral_typed,observed_numeral_typed.
 - apply equality_reflexivity_application;auto using zero_typed,observed_zero_typed.
 - destruct(ready t). apply successor_congruence_application;auto using numeral_typed,observed_numeral_typed.
 - destruct(ready t1),(ready t2);apply(binary_typed false);assumption.
 - destruct(ready t1),(ready t2);apply(binary_typed true);assumption.
Qed.
End Evaluation.
Print Assumptions typed.
