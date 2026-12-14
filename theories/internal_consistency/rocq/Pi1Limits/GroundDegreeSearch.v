(** The exhaustive selector scans nested prefixes. Its first answer depends
    only on the classifier, even if its proofs of termination are unrelated.
    This identifies the missing search budget in an internal use of this route. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Logic.ConstructiveEpsilon Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Inversions Preservation.
From PTSrk.NormalizationComplexity Require Import Rank Bounds SortBounds AutomaticBound RedexRanks.
From Interpretation_of_R Require Import DirectRKernel DirectREval DirectRDerivationCertificates DirectRWitnessSearch.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax DirectRTheorem7.
From FiniteReflection Require Diagram Reading.
From CutTransfer Require Prefix Transfer.
From Pi1Limits Require Import GroundDegree.
Import DirectRKernel.Core WitnessSearch DerivationCertificates RankEstimate.
Unset Implicit Arguments.

Lemma append_scan xs ys A t : scan xs A = Some t -> scan (xs ++ ys) A = Some t.
Proof.
 induction xs as [|c xs ih]; [discriminate|]. cbn [List.app scan].
 destruct (derive c ε) as [[p B]|]; [destruct (RkEval.term_eqb B A)|]; auto.
Qed.
Lemma search_persists i j A t : i <= j -> search i A = Some t -> search j A = Some t.
Proof. induction 1; intro prev; [exact prev|apply append_scan, IHle, prev]. Qed.
Lemma output_stage A H : exists i, search i A = Some (proj1_sig (witness A H)).
Proof.
 unfold witness.
 destruct (constructive_indefinite_ground_description_nat _ _ _) as [i ok].
 exists i. unfold found in ok.
 generalize (scan_sound (trees i) A). unfold search in *.
 destruct (scan (trees i) A); [reflexivity|discriminate].
Qed.
Theorem witness_unique A H H' : proj1_sig (witness A H) = proj1_sig (witness A H').
Proof.
 destruct (output_stage A H) as [i left], (output_stage A H') as [j right].
 pose proof (search_persists _ _ _ _ (Nat.le_max_l i j) left).
 pose proof (search_persists _ _ _ _ (Nat.le_max_r i j) right). congruence.
Qed.

Lemma fixed_interior n (t:Term nat n) : forall G T d N,
 @wf nat RankSorts n G -> ContextLiterals G d -> ContextNodes G N ->
 maxRankLiteral t <= d -> nodes t <= N -> Typed G t T -> inside G t (S(d+N)).
Proof.
 induction t as [n i|n A left B right|n i|n A left b right|n f left u right];
   intros G T d N wfG lit ctx literals size typed; cbn [inside]; try exact I.
 - destruct (Π_inversion RankSorts _ _ _ typed) as (a & b & c & rule & dom & cod & eq).
   split.
   + intros q atsort. pose proof (typed_sort_rank_bound G _ _ d wfG lit literals atsort); lia.
   + cbn [maxRankLiteral nodes] in literals,size.
     split; [eapply left; eauto; lia|eapply right; [eapply wf_cons; eassumption|
       split; [exact lit|lia]|split; [exact ctx|lia]|lia|lia|exact cod]].
 - destruct (λ_inversion RankSorts _ _ _ typed) as (a & B & dom & body & eq).
   split; [intros r hr; eapply type_rank_syntax_bound; eassumption|].
   cbn [maxRankLiteral nodes] in literals,size.
   split; [eapply left; eauto; lia|eapply right; [eapply wf_cons; eassumption|
     split; [exact lit|lia]|split; [exact ctx|lia]|lia|lia|exact body]].
 - destruct (app_inversion RankSorts _ _ _ typed) as (A & B & fn & arg & eq).
   cbn [maxRankLiteral nodes] in literals,size.
   split; [intros r hr; eapply type_rank_syntax_bound; eauto; lia|].
   split; [eapply left|eapply right]; eauto; lia.
Qed.

Lemma fixed_bound (t T:Term nat 0) : Typed ε t T -> bounded ε t (conservativeRank t).
Proof.
 intro typed; split.
 - intros r hr; eapply type_rank_syntax_bound; eauto using wf_empty, Nat.le_refl; exact I.
 - eapply fixed_interior; eauto using wf_empty, Nat.le_refl; exact I.
Qed.

Definition classifier b p := FirstOrder.sentence_translation (FunctionalSyntax.neg (Reading.close (Prefix.stage b) p)).
Theorem same_refuter b p i j (bad_i : ~ Diagram.T.den i 0 p) (bad_j : ~ Diagram.T.den j 0 p) :
 proj1_sig (@Transfer.refute b p i bad_i) = proj1_sig (@Transfer.refute b p j bad_j).
Proof. apply witness_unique. Qed.

(* An externally obtained first counterstage pays for all later uses. The
   integer below also bounds every binder and application in the chosen
   original term. Computing it still runs the original witness search. *)
Theorem from_counterstage b p i (bad_i : ~Diagram.T.den i 0 p) :
 let fixed := proj1_sig (@Transfer.refute b p i bad_i) in
 forall j (bad_j : ~Diagram.T.den j 0 p),
 let t := proj1_sig (@Transfer.refute b p j bad_j) in
 Typed ε t (classifier b p) /\ bounded ε t (conservativeRank fixed) /\
 RedexBound ε t (conservativeRank fixed).
Proof.
 cbv zeta; intros j bad_j. rewrite (same_refuter b p j i bad_j bad_i).
 pose proof (proj2_sig (@Transfer.refute b p i bad_i)) as typed.
 exact (conj typed (conj (fixed_bound _ _ typed) (conservative_rank_sound _ _ typed))).
Qed.

Print Assumptions witness_unique.
Print Assumptions from_counterstage.
