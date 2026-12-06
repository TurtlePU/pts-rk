(** The hard part of R4 is producing its flat alternatives. Eliminating
    those alternatives consumes a list of rank-seven continuations. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From PTSrk.NormalizationComplexity Require Import RedexRanks.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder
 DirectRFunctionalTerms DirectRFunctionalBounded DirectRFunctionalFormulaLogic
 DirectRFunctionalSyntax DirectRFunctionalAxioms.
From Pi1Limits Require Import GroundDegree.
Import ListNotations Codes Core Structural NegativeLogic FirstOrder.
Unset Implicit Arguments.

Definition arrow_rank a b := Nat.max (S a) b.
Fixpoint level {k} (p : formula k) :=
  match p with
  | equal _ _ | less_equal _ _ => 6
  | falsity => 1
  | implication A B => arrow_rank (level A) (level B)
  | conjunction A B => S (arrow_rank (level A) (arrow_rank (level B) 1))
  | disjunction A B => arrow_rank (S (level A)) (arrow_rank (S (level B)) 1)
  | universal A => Nat.max 4 (arrow_rank 12 (level A))
  | existential A => S (Nat.max 4 (arrow_rank 12 (arrow_rank (level A) 1)))
  end.

Theorem formation {k} (p : formula k) : forall n (G : Ctx nat n) env,
 (forall i, Typed G (env i) (lift_closed Domain)) ->
 Typed G (translate_formula p env) (𝓤 (level p)).
Proof.
 induction p; intros n' G env vars; cbn [level translate_formula].
 - apply FunctionalBounded.equality_formation; apply FunctionalTerms.term_typed; exact vars.
 - apply FunctionalBounded.order_formation; apply FunctionalTerms.term_typed; exact vars.
 - apply bottom_in_context.
 - apply arrow_formation; auto.
 - apply neg_formation, arrow_formation; [auto|apply arrow_formation; auto using bottom_in_context].
 - cbn [FlatOr fold_right].
   apply arrow_formation; [apply neg_formation;auto|].
   apply arrow_formation; [apply neg_formation;auto|apply bottom_in_context].
 - apply (@tPi _ _ _ _ 3 (arrow_rank 12 (level p))).
   + apply FunctionalFormulaLogic.domain_in_context.
   + apply arrow_formation; [apply DirectRFunctionalCases.FunctionalCases.good_at_formation; exact (tV (G & lift_closed Domain) fzero)|
       apply IHp,FunctionalFormulaLogic.environment_extend,vars].
 - apply neg_formation, (@tPi _ _ _ _ 3 (arrow_rank 12 (arrow_rank (level p) 1))).
   + apply FunctionalFormulaLogic.domain_in_context.
   + apply arrow_formation; [apply DirectRFunctionalCases.FunctionalCases.good_at_formation; exact (tV (G & lift_closed Domain) fzero)|].
     apply arrow_formation; [apply IHp,FunctionalFormulaLogic.environment_extend,vars|apply bottom_in_context].
Qed.

Lemma level_substitution {m} (p:formula m) : forall n (s:Fin m->term n),
 level (FunctionalSyntax.fsubst s p) = level p.
Proof. induction p; intros; cbn [FunctionalSyntax.fsubst level]; now rewrite ?IHp1, ?IHp2, ?IHp. Qed.

Definition alternatives {n} (xs:list (Term nat n)) := FlatOr xs.
Lemma flat_level {n} (G:Ctx nat n) xs :
 Forall (fun A => Typed G A (𝓤 6)) xs ->
 Typed G (alternatives xs) (𝓤 (if xs then 1 else 8)).
Proof.
 intro grades; induction grades as [|A xs atom tail ih]; [apply bottom_in_context|].
 change (Typed G (Arrow (Neg A) (alternatives xs)) (𝓤 8)).
 destruct xs; exact (arrow_formation G _ _ 7 _ (neg_formation G _ 6 atom) ih).
Qed.

(* Each branch proof is a continuation for the corresponding equality.
   The same object-language Bottom is threaded through the whole chain. *)
Theorem eliminate {n} (G:Ctx nat n) cap xs ks :
 @wf nat RankSorts n G -> 8 <= cap ->
 Forall (fun A=>Typed G A (𝓤 6)) xs ->
 Forall2 (fun A k => Typed G k (Neg A) /\ inside G k cap) xs ks ->
 forall f, Typed G f (alternatives xs) -> inside G f cap ->
 let result := fold_left (@app nat n) ks f in
 Typed G result (lift_closed Bottom) /\ inside G result cap.
Proof.
 intros wfG room grades handlers. induction handlers as [|A k xs ks one rest ih];
   intros f typed labels; [exact (conj typed labels)|].
 inversion grades as [|? ? atom atoms]; subst. destruct one as [handler safe].
 assert (head : ranks G f cap).
 { intros q qr. pose proof (flat_level G _ grades) as sort.
   assert (q=8) by (eapply type_rank_unique; [exact wfG|exact qr|eexists; split; eassumption]).
   lia. }
 apply ih; [exact atoms| eapply arrow_application; [exact typed|exact handler]|
    exact (conj head (conj labels safe))].
Qed.

Lemma bounded_choices_level {n} (t:term n) xs :
 level (FunctionalSyntax.flat_disjunction
    (map (fun i=>equal t (FunctionalSyntax.numeral i)) xs)) = if xs then 1 else 8.
Proof.
 induction xs; [reflexivity|].
 change (arrow_rank 7 (level (FunctionalSyntax.flat_disjunction (map (fun i=> equal t (FunctionalSyntax.numeral i)) xs))) = 8).
 rewrite IHxs; destruct xs; reflexivity.
Qed.

Lemma bound_axiom_level k :
 level (@universal 0 (implication (less_equal (variable fzero) (FunctionalSyntax.numeral k))
   (FunctionalSyntax.flat_disjunction (map (fun i=>equal (variable fzero) (FunctionalSyntax.numeral i))
      (seq 0 (S k)))))) = 13.
Proof.
 cbn [level]; rewrite bounded_choices_level. reflexivity.
Qed.

Print Assumptions formation.
Print Assumptions eliminate.
Print Assumptions bound_axiom_level.
