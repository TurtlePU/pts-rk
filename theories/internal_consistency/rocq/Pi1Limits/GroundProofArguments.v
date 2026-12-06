(** Apply a fixed guarded universal proof to any list of numeral inputs.
    Count the nodes of the original numeral and its Good proof, including
    the copy of the preceding numeral at every successor. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Typing Context Ranks Preservation.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRFoundations.
From Pi1Limits Require Import GroundDegree GroundDegreeDiagram.
Import DirectRKernel.Core Structural Codes Foundations FirstOrder ListNotations.
Unset Implicit Arguments.

Definition coefficient := S(nodes Codes.zero+nodes Codes.successor+nodes good_zero_proof+nodes good_succ_proof).
Lemma num_size k : nodes(numeral k)=nodes Codes.zero+k*S(nodes Codes.successor).
Proof. induction k;cbn [numeral Nat.mul nodes];lia. Qed.
Lemma good_size k : nodes(admitted_numeral k)<=coefficient*(S k)^2.
Proof.
 induction k;cbn [admitted_numeral apps fold_left];[change(nodes good_zero_proof<=coefficient*1);rewrite Nat.mul_1_r;unfold coefficient;lia|].
 cbn [nodes];rewrite num_size. cbn [Nat.pow] in *. unfold coefficient in *;nia.
Qed.
Lemma feed_size {n} (p:Term nat n) k : nodes(feed p k)<=nodes p+3*coefficient*(S k)^2+2.
Proof.
 unfold feed,lift_closed;cbn [nodes];rewrite !nodes_rename,num_size. pose proof (good_size k).
 cbn [Nat.pow] in *. unfold coefficient in *;nia.
Qed.
Fixpoint quantify n : formula n->formula 0 := match n with
 |0=>fun p=>p |S k=>fun p=>quantify k(universal p) end.
Definition vacant {n} (i:Fin 0) : Term nat n := match i with end.
Fixpoint run {n} (f:Term nat n) k : (Fin k->nat)->Term nat n :=
 match k with
 | 0=>fun _=>f
 | S j=>fun v=>feed(run f j(fun i=>v(fsucc i)))(v fzero)
 end.
Definition digits {n k} (v:Fin k->nat) (i:Fin k) := @lift_closed n (numeral(v i)).
Lemma aligned {n k} (v:Fin (S k)->nat)(p:formula (S k)):
 translate_formula p (fin_match (@lift_closed n (numeral(v fzero))) (digits (fun i=>v(fsucc i)))) =
 translate_formula p (digits v).
Proof. apply DirectRFunctionalTranslation.FunctionalTranslation.formula_ext;intro i;dependent elimination i;reflexivity. Qed.
Lemma run_typed k (p:formula k) : forall n (D:Ctx nat n) f (v:Fin k->nat),
 Typed D f (translate_formula (quantify k p) vacant) ->
 Typed D (run f k v)(translate_formula p(digits v)).
Proof.
 revert p;induction k;intros p n D f v root.
 - replace (translate_formula p (digits v)) with (@translate_formula 0 p n vacant);[exact root|].
   apply DirectRFunctionalTranslation.FunctionalTranslation.formula_ext;intro i;inversion i.
 - rewrite <-aligned. apply feed_typed;apply(IHk (universal p));exact root.
Qed.
Lemma run_bound k (p:formula k) : forall n (D:Ctx nat n) f (v:Fin k->nat) d,
 @wf nat RankSorts n D -> 14<=d ->
 Typed D f (translate_formula (quantify k p) vacant) ->
 bounded D f d -> bounded D (run f k v) d.
Proof.
 revert p;induction k;intros p n D f v d target enough root before;[exact before|].
 eapply feed_bound;[exact target|exact enough|exact (run_typed _ p n D f v root)|].
 eapply(IHk (universal p));eassumption.
Qed.
Lemma run_size {n} (f:Term nat n) k (v:Fin k->nat) bound : (forall i,v i<=bound) ->
 nodes(run f k v)<=nodes f+k*(3*coefficient*(S bound)^2+2).
Proof.
 revert v;induction k;intros v small;[cbn;lia|]. cbn [run].
 specialize(IHk (fun i=>v(fsucc i)) (fun i=>small(fsucc i))).
 pose proof(feed_size(run f k(fun i=>v(fsucc i)))(v fzero)).
 specialize(small fzero);cbn [Nat.pow] in *;nia.
Qed.
Print Assumptions run_typed.
Print Assumptions run_bound.
Print Assumptions run_size.
