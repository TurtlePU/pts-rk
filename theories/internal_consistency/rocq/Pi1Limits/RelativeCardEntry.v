(** Install the two cardinal tags beyond the input tuple of ConstructiveMargin.
    The same valuation and the same tags serve every term and every scheme. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Theories Syntax HSetoidSemantics HCardinalBoundedFormulas.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardOrdinals
 RelativeCardCore RelativeCardTerms RelativeCardValues RelativeCardBase.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Definition extend k (v:hs_valuation M) z one : hs_valuation M :=
  fun i=>if i <? k then v i else if i =? k then z else one.
Lemma preserve k v z one i : i<k -> extend k v z one i=v i.
Proof. intro hi. unfold extend. now rewrite (proj2 (Nat.ltb_lt i k) hi). Qed.
Lemma natural_input (v:hs_valuation M) i (all:forall n,RelativeDomain.margin B M n (v i)) :
  RelativeCardOrdinals.natural_core B M (v i).
Proof.
  split;[exact (proj1 (proj1 (RelativeDomain.at_margin B M 0 _) (all 0)))|].
  intro n. exact (proj2 (proj1 (RelativeDomain.at_margin B M n _) (all n))).
Qed.
Theorem from_tuple k (v:hs_valuation M) (positive:0<k)
  (fit:forall i,i<k->forall n,RelativeDomain.margin B M n (v i)) :
  J (exists z one,let w:=extend k v z one in
    core z /\ core one /\ RelativeCardOrdinals.empty_set B M z /\
    (forall x,R x one <-> E x z) /\ (E z one -> B) /\
    (forall t,J (exists x,core x /\ RelativeCardTerms.value B M (Var k)(Var (S k)) t w x /\
      forall y,RelativeCardTerms.value B M (Var k)(Var (S k)) t w y -> E x y)) /\
    forall i a b p,(i=1 \/ i=5 \/ i=7 \/ i=9) -> ea_base_formula i a b=Some p ->
      RelativeRecovery.interpret B M w (hcf_translate (Var k)(Var (S k)) p)).
Proof.
  assert (input:forall i,i<k->core (v i)).
  { intros i hi. apply RelativeCardCore.natural_in_core;[exact hm|apply natural_input,fit,hi]. }
  intro no. apply (RelativeCardCore.tags B M hm (v 0) (input 0 positive)).
  intros [z [one [cz [co [empty [single apart]]]]]]. apply no. exists z,one.
  pose (w:=extend k v z one).
  assert (env:forall i,core (w i)).
  { intro i. unfold w,extend. destruct (i <? k) eqn:lt;[apply input,Nat.ltb_lt,lt|].
    destruct (i =? k);assumption. }
  split;[exact cz|]. split;[exact co|]. split;[exact empty|]. split;[exact single|]. split;[exact apart|]. split.
  - intros t reject. apply (RelativeCardTerms.total B M hm (Var k)(Var (S k)) t w (env k)(env (S k)) env).
    intros [x [cx row]]. apply reject. exists x. split;[exact cx|]. split;[exact row|].
    intros y other. exact (RelativeCardValues.unique B M hm (Var k)(Var (S k)) t w x y row other).
  - exact (RelativeCardBase.four_schemes B M hm (Var k)(Var (S k)) w (env k)(env (S k)) env).
Qed.
Lemma tag_values k v z one : extend k v z one k=z /\ extend k v z one (S k)=one.
Proof.
  unfold extend. rewrite Nat.ltb_irrefl,Nat.eqb_refl,(proj2 (Nat.ltb_ge (S k) k) ltac:(lia)),
    (proj2 (Nat.eqb_neq (S k) k) ltac:(lia)). auto.
Qed.
End Objects.
Print Assumptions from_tuple.
Print Assumptions tag_values.
