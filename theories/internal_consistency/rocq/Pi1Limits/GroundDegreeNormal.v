(** In a beta-normal active spine the operator is neutral. Its rank is
    bounded by a declaration in the context. This controls even latent
    lambda grades in arguments and bodies. Products and lambda annotations
    are inactive in DegreeCaps. Normality itself includes annotations. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Typing Context Ranks Inversions Preservation Reduction.
From PTSrk.NormalizationComplexity Require Import RedexRanks SortBounds Greedy
 Descent AutomaticBound.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax DirectRTheorem7.
From CutTransfer Require Transfer.
From FiniteReflection Require Diagram Reading.
From CutTransfer Require Prefix.
From Pi1Limits Require Import GroundDegree GroundDegreeCases GroundDegreeSearch.
Import ListNotations DirectRKernel.Core FirstOrder.
Unset Implicit Arguments.

Fixpoint live {n} (G:Ctx nat n) (t:Term nat n) d : Prop :=
 match t with
 | lam A b => ranks G t d /\ live (G & A) b d
 | app f u => ranks G f d /\ live G f d /\ live G u d
 | _ => True
 end.

Definition environment {n} (G:Ctx nat n) d :=
 forall i, exists r, Typed G (G !! i) (𝓤 r) /\ r<=d.

Lemma extend_bound {n} (G:Ctx nat n) A a d :
 environment G d -> Typed G A (𝓤 a) -> a<=d -> environment (G & A) d.
Proof.
 intros old dom room i; dependent elimination i as [fzero|fsucc i].
 - exists a; split; [exact (weakening RankSorts _ _ A dom)|exact room].
 - destruct (old i) as (r & formed & small). exists r; split;
   [exact (weakening RankSorts _ _ A formed)|exact small].
Qed.

Lemma normal_callee {n} (f:Term nat n) : forall G U V d,
 @wf nat RankSorts n G -> environment G d -> normalb f=true -> isLambda f=false ->
 Typed G f (Π U V) -> ranks G f d.
Proof.
 induction f as [n i|n A left B right|n i|n A left b right|n h left u right];
   intros G U V d wfG env normal no typed.
 - destruct (𝓤_inversion RankSorts _ _ typed) as (s & ax & eq).
   exfalso; exact (product_not_sort _ _ _ eq).
 - destruct (Π_inversion RankSorts _ _ _ typed) as (a & b & s & ax & dom & cod & eq).
   exfalso; exact (product_not_sort _ _ _ eq).
 - destruct (env i) as (s & formed & fit). intros q hq; replace q with s; [exact fit|].
   eapply type_rank_unique; [exact wfG|exists (G !! i); split; [apply tV|exact formed]|exact hq].
 - discriminate.
 - cbn [normalb] in normal. apply andb_true_iff in normal as [both notlam].
   apply andb_true_iff in both as [hn un]; apply negb_true_iff in notlam.
   destruct (app_inversion RankSorts _ _ _ typed) as (A & B & head & arg & eq).
   destruct (typing_type_rank _ _ _ wfG head) as [s hs]. intros r hr.
   eapply Nat.le_trans; [exact (application_rank_le_function G h u r s wfG hr hs)|
      exact (left G A B d wfG env hn notlam head s hs)].
Qed.

Theorem normal_labels {n} (t:Term nat n) : forall G T r d,
 @wf nat RankSorts n G -> environment G d -> normalb t=true ->
 Typed G t T -> Typed G T (𝓤 r) -> r<=d -> live G t d.
Proof.
 induction t as [n i|n A left B right|n i|n A left b right|n f left u right];
   intros G T r d wfG env normal typed formed room; try exact I.
 - apply andb_true_iff in normal as [_ bn].
   destruct (λ_inversion RankSorts _ _ _ typed) as (a & B & dom & body & eq).
   pose proof (wf_cons _ wfG dom) as extended.
   destruct (type_is_correct _ _ body extended) as [s cod].
   pose proof (convertible_sort_rank G T (Π A B) r (Nat.max (S a) s)
      wfG formed (tPi dom cod) eq) as rank_eq.
   split.
   + intros q hq. replace q with r; [exact room|].
     exact (type_rank_unique G (lam A b) r q wfG (ex_intro _ T (conj typed formed)) hq).
   + eapply right; [exact extended|eapply extend_bound; [exact env|exact dom|lia]|
       exact bn|exact body|exact cod|lia].
 - apply andb_true_iff in normal as [both notlam]. apply andb_true_iff in both as [fn un].
   apply negb_true_iff in notlam.
   destruct (app_inversion RankSorts _ _ _ typed) as (A & B & head & arg & eq).
   pose proof (normal_callee f G A B d wfG env fn notlam head) as capped.
   destruct (type_is_correct _ _ head wfG) as [s product].
   assert (fit:s<=d) by (apply capped; exists (Π A B); auto).
   destruct (product_rank_components G A B s product) as (a & b & dom & cod & grade & lt & le).
   split; [exact capped|]. split.
   + eapply left; eassumption.
   + eapply right; [exact wfG|exact env|exact un|exact arg|exact dom|lia].
Qed.

Lemma normal_no_redex {n} (G:Ctx nat n) t r (occ:RedexRank G t r) :
 normalb t = false.
Proof. induction occ; cbn [normalb isLambda]; rewrite ?IHocc; now rewrite ?andb_false_r. Qed.

Definition normal_proof (t:Term nat 0) := rounds (conservativeRank t) t.

Theorem normal_replacement t T r (typed:Typed ε t T) (formed:Typed ε T (𝓤 r)) :
 let u:=normal_proof t in
 reduces_to nat 0 t u /\ Typed ε u T /\ normalb u=true /\ live ε u r /\ RedexBound ε u 0.
Proof.
 pose proof (rounds_sound (conservativeRank t) t) as path.
 pose proof (subject_reduction' _ _ _ typed wf_empty path) as result.
 assert (normal:normalb (normal_proof t)=true) by
   (eapply bounded_rounds_normal; [constructor|exact typed|exact (conservative_rank_sound _ _ typed)]).
 split; [exact path|]. split; [exact result|]. split; [exact normal|]. split.
 - eapply normal_labels; [constructor|intro i; inversion i|exact normal|exact result|exact formed|apply Nat.le_refl].
 - intros q hq. rewrite (normal_no_redex _ _ _ hq) in normal. discriminate.
Qed.

Theorem deduction A (proof:FunctionalSyntax.derives [] A) :
 let original := proj1_sig (DirectRTheorem7.Theorem7.effective_deduction A proof) in
 let u := normal_proof original in
 reduces_to nat 0 original u /\ Typed ε u (sentence_translation A) /\
 normalb u=true /\ live ε u (level A) /\ RedexBound ε u 0.
Proof.
 apply normal_replacement; [exact (proj2_sig (DirectRTheorem7.Theorem7.effective_deduction A proof))|
   apply formation; intros i; inversion i].
Qed.

Definition finite_bound k : formula 0 :=
 universal (implication (less_equal (variable fzero) (FunctionalSyntax.numeral k))
   (FunctionalSyntax.flat_disjunction (map (fun i=>equal (variable fzero) (FunctionalSyntax.numeral i))
      (seq 0 (S k))))).
Definition finite_comparison k : formula 0 :=
 universal (FunctionalSyntax.flat_disjunction
    [less_equal (variable fzero) (FunctionalSyntax.numeral k);
     less_equal (FunctionalSyntax.numeral k) (variable fzero)]).

Theorem finite_axioms k : forall A, A=finite_bound k \/ A=finite_comparison k ->
 exists u, Typed ε u (sentence_translation A) /\ live ε u 13 /\ RedexBound ε u 0.
Proof.
 intros A cases; destruct cases as [eq|eq]; subst A.
 - pose proof (deduction _ (FunctionalSyntax.theory 0 [] _ (FunctionalSyntax.ax_bound k))) as selected.
   destruct selected as [path [typed [normal [capped redex]]]].
   eexists; split; [exact typed|]. split; [|exact redex].
   rewrite bound_axiom_level in capped. exact capped.
 - destruct (deduction _ (FunctionalSyntax.theory 0 [] _ (FunctionalSyntax.ax_compare k)))
     as [path [typed [normal [capped redex]]]].
   eexists; split; [exact typed|]. exact (conj capped redex).
Qed.

Definition degree b p := level (FunctionalSyntax.neg (Reading.close (Prefix.stage b) p)).
Theorem counterdiagram b p k (bad:~Diagram.T.den k 0 p) :
 let original := proj1_sig (@Transfer.refute b p k bad) in
 let u := normal_proof original in
 reduces_to nat 0 original u /\ Typed ε u (classifier b p) /\
 normalb u=true /\ live ε u (degree b p) /\ RedexBound ε u 0.
Proof.
 apply normal_replacement; [exact (proj2_sig (@Transfer.refute b p k bad))|
   apply formation; intros i; inversion i].
Qed.

Lemma closed_function f A B (normal:normalb f=true) (typed:Typed ε f (Π A B)) :
 isLambda f=true.
Proof.
 destruct (isLambda f) eqn:shape; [reflexivity|].
 assert (env:environment ε 0) by (intro i; inversion i).
 destruct (type_is_correct _ _ typed wf_empty) as [s formed].
 pose proof (normal_callee f ε A B 0 wf_empty env normal shape typed s
   (ex_intro _ _ (conj typed formed))) as bound.
 destruct (product_rank_components ε A B s formed) as (a & b & dom & cod & eq & lower & upper).
 lia.
Qed.

Lemma root_redex {n} (f:Term nat n) G u A B r :
 isLambda f=true -> Typed G f (Π A B) -> Typed G (Π A B) (𝓤 r) -> RedexRank G (app f u) r.
Proof. destruct f; intros shape typed formed; try discriminate; eapply rr_beta; eassumption. Qed.

Theorem counterdiagram_root_redex b p k (bad:~Diagram.T.den k 0 p) (arg:Term nat 0) :
 let u:=normal_proof (proj1_sig (@Transfer.refute b p k bad)) in
 RedexRank ε (app u arg) (degree b p).
Proof.
 destruct (counterdiagram b p k bad) as [_ [typed [normal _]]].
 apply (root_redex _ ε arg (Transfer.diagram_type b p) (shift CommonCodes.Bottom) (degree b p));
   [eapply closed_function; [exact normal|exact typed]|exact typed|].
 change (Typed ε (classifier b p) (𝓤 (degree b p))).
 apply formation; intros i; inversion i.
Qed.

Print Assumptions normal_labels.
Print Assumptions deduction.
Print Assumptions finite_axioms.
Print Assumptions counterdiagram.
Print Assumptions counterdiagram_root_redex.
