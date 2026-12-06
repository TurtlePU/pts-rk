(** The two equality transports needed by a bounded decision. The sequent
    is fixed before the choice of numeral and context of the live variable. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Inversions Preservation.
From PTSrk.NormalizationComplexity Require Import Bounds RedexRanks.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRFunctionalSyntax
 DirectRFunctionalBounded DirectRFoundations.
From Pi1Limits Require Import GroundDegree GroundDegreeNormal GroundDegreeMarks GroundDegreeCases
 GroundProofSequent GroundOpenTransport.
Import ListNotations DirectRKernel.Core Structural NegativeLogic Codes FirstOrder FunctionalSyntax.
Unset Implicit Arguments.

Section Choices.
Context {k:nat}.
Local Abbreviation x := (@variable (S(S k)) (fsucc fzero)).
Local Abbreviation y := (@variable (S(S k)) fzero).
Variable P:formula (S(S(S k))).
Definition ports forward := if forward:bool then [instantiate P x;neg(instantiate P y)]
 else [neg(instantiate P x);instantiate P y].
Definition goal := neg(equal x y).
Lemma conflict forward:derives (ports forward) goal.
Proof.
 destruct forward;unfold ports,goal,neg;apply implication_intro.
 - eapply implication_elim with(A:=instantiate P y);[apply hypothesis;cbn;auto|].
   eapply equality_replace with(A:=P)(t:=x);apply hypothesis;cbn;auto.
 - eapply implication_elim with(A:=instantiate P y);[|apply hypothesis;cbn;auto].
   eapply equality_replace with(A:=neg P)(t:=x)(u:=y);apply hypothesis;cbn;auto.
Qed.
End Choices.

(* Consume the flat disjunction one continuation at a time. Its types can
   grow with the number of cases. The rank needed for each call stays at 8. *)
Lemma fold {n} (G:Ctx nat n) xs ks d (wfG:@wf nat RankSorts n G)(room:8<=d)
 (formed:Forall(fun A=>Typed G A (𝓤 6))xs)
 (handlers:Forall2(fun A k=>Typed G k(Neg A) /\ live G k d)xs ks):
 forall f,Typed G f(FlatOr xs)->live G f d ->
 let t:=fold_left (@app nat n) ks f in
 Typed G t (lift_closed Bottom) /\ live G t d /\ nodes t=nodes f+cost ks.
Proof.
 induction handlers as[|A a As ks port rest ih];intros f typed paid.
 - split;[exact typed|]. split;[exact paid|apply cost_exact].
 - inversion formed as[|? ? hA hAs];subst. destruct port as[handler fee].
   assert(rank:ranks G f d).
   { intros r proof. assert(r=8)by(eapply type_rank_unique;[exact wfG|exact proof|
       exists(FlatOr(A::As));split;[exact typed|exact(flat_level G _ formed)]]).
     lia. }
   destruct(ih hAs (app f a) (arrow_application _ _ _ _ _ typed handler)
     (conj rank (conj paid fee)))as[term [labels len]].
   split;[exact term|]. split;[exact labels|apply cost_exact].
Qed.

Definition valuation {k n} (t:Term nat n)(env:Fin k->Term nat n)i :=
 fin_match (lift_closed(Codes.numeral i))(fin_match t env).
Definition handler {k n} (P:formula(S(S(S k)))) mode (t:Term nat n) env i good actual :=
 term_at _ (ports P mode) goal (conflict P mode) (valuation t env i) good actual.
Theorem one {k n} (P:formula(S(S(S k)))) mode (G:Ctx nat n) t env i good actual d
 (wfG:@wf nat RankSorts n G)(room:limit _ _ _ (conflict P mode)<=d)
 (digits:forall j,let u:=valuation t env i j in Typed G u(lift_closed Codes.Domain) /\ live G u d)
 (guards:forall j,Typed G(good j)(Codes.GoodAt(valuation t env i j)) /\ live G(good j)d)
 (proofs:Forall2(fun A a=>Typed G a(translate_formula A(valuation t env i)) /\ live G a d)(ports P mode)actual):
 let h:=handler P mode t env i good actual in
 Typed G h(Neg(Codes.EqAt t(lift_closed(Codes.numeral i)))) /\ live G h d /\
 nodes h= nodes(operator _ _ _ (conflict P mode))+
 argument_cost _ (valuation t env i)good + cost actual.
Proof. exact(price _ _ _ (conflict P mode) G _ _ _ d wfG room digits guards proofs). Qed.
Print Assumptions one.
Print Assumptions fold.
