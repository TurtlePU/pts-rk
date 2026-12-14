(** Extend the standard numerals by a free choice of diagram parameters.
    Arithmetic on two standard numerals is ordinary arithmetic. An expression
    involving the new period can report an arbitrary H atom. The second
    component of a truth value is compared by logical equivalence. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Import HSetoidSemantics.
From Uniform Require FiniteTable.
From ModelTruth Require Table.
From Pi1Limits Require FirstOrderModel.
Import FirstOrder FunctionalSyntax ListNotations.
Module R:=FirstOrderModel.
Unset Implicit Arguments.

Section Structure.
Variable H:h_setoid_structure.
Local Abbreviation X:=(hs_carrier H).
Variable initial:hs_valuation H.
Definition valuation xs i := nth i xs (initial (i-length xs)).
Definition query i xs := match Table.decode i with
 | Some a=>hs_formula_denote H (valuation xs) a | None=>False end.
Inductive address:=bare (n:nat)|named (i:nat)(env:list X).
Definition answer a:=match a with
 | bare n=>exists i,n=S(FiniteTable.address i 0) /\ query i []
 | named i env=>query i env end.
Inductive token:Type:=
 | digit (n:nat) | object (x:X) | last | radix | period | truth | other
 | word (env:list X) | place (env:list X)
 | mixed (i:nat)(env:list X) | square (i:nat)(env:list X) | index (i:nat)(env:list X)
 | successor_index (a:address) | multiple (a:address) | factor (a:address).
Definition point:=(token*Prop)%type.
Definition tag (t:token):point:=(t,True).
Definition bit (p:Prop):point:=(truth,p).
Definition view t:=match t with object x=>x|_=>initial 0 end.
Definition stack t:=match t with word env=>env|_=>[] end.
Definition environment xs:=match xs with []=>tag(digit 0)|_=>tag(word xs) end.
Definition same (a b:point):=fst a=fst b /\ (fst a=truth -> (snd a<->snd b)).
Definition succ (x:point):=tag(match fst x with
 | digit n=>digit(S n)|last=>radix|index i xs=>successor_index(named i xs)
 | multiple a=>factor a|_=>other end).
Definition add (a b:point):=tag(match fst a,fst b with
 | digit i,digit j=>digit(i+j) | a,place xs=>word(view a::xs)
 | digit i,word xs=>mixed i xs | square i xs,digit _=>index i xs
 | _,_=>other end).
Definition mult (a b:point):=match fst b with
 | radix=>tag(place(stack(fst a)))
 | period=>tag(match fst a with digit n=>multiple(bare n)
                | successor_index id=>multiple id | _=>other end)
 | factor id=>bit(answer id)
 | digit j=>tag(match fst a with digit i=>digit(i*j)|_=>other end)
 | mixed _ _=>tag(match fst a with mixed i xs=>square i xs|_=>other end)
 | _=>tag other end.
Definition order (a b:point):Prop:=match fst a,fst b with
 |digit i,digit j=>i<=j | _,digit _=>False | _,_=>True end.
Definition model:R.structure:={|R.carrier:=point;R.z:=tag(digit 0);R.next:=succ;
 R.plus:=add;R.times:=mult;R.same:=same;R.leq:=order|}.
Lemma equal_same x y:x=y -> same x y.
Proof. intros ->;split;auto;intros;reflexivity. Qed.
Lemma congruent:R.congruence model.
Proof.
 constructor;change (R.carrier model) with point in *.
 - intro x;apply equal_same;reflexivity.
 - intros x y [eq pr];split;[symmetry;exact eq|intro t;apply iff_sym,pr;congruence].
 - intros x y z [xy p][yz q];split;[congruence|intro t;transitivity(snd y);[apply p|apply q];congruence].
 - intros x y [xy _];apply equal_same;change (succ x=succ y);unfold succ;now rewrite xy.
 - intros a b c d [ab _][cd _];apply equal_same;change (add a c=add b d);unfold add;now rewrite ab,cd.
 - intros a b c d [ab _][cd _];apply equal_same;change (mult a c=mult b d);unfold mult;now rewrite ab,cd.
 - intros a b c d [ab _][cd _];change(order a c <->order b d);unfold order;now rewrite ab,cd.
Qed.
Lemma numeral_at {n} v i :@R.term_at model n v(numeral i)=tag(digit i).
Proof. induction i;cbn [numeral R.term_at];[reflexivity|now rewrite IHi]. Qed.
Lemma list_true {n} (v:Fin n->point) xs p (inside:In p xs) (yes:R.formula_at model v p):
 R.formula_at model v (flat_disjunction xs).
Proof. induction xs as [|a xs ih];[contradiction|].
 cbn [flat_disjunction fold_right neg R.formula_at]. destruct inside as [<-|inside];tauto.
Qed.
Theorem schemes n A (pr:@axiom n A) v:R.formula_at model v A.
Proof.
 destruct pr.
 - cbn [R.formula_at R.term_at];rewrite !numeral_at;apply equal_same;reflexivity.
 - cbn [R.formula_at R.term_at];rewrite !numeral_at;apply equal_same;reflexivity.
 - cbn [neg R.formula_at];rewrite !numeral_at;intros [eq _];apply H0;injection eq;auto.
 - intros x below;change(order x (R.term_at model (R.extend model v x) (numeral k))) in below;rewrite numeral_at in below.
   assert (parts:exists i,i<=k /\ same x (tag(digit i))).
   { destruct x as [t val];destruct t;cbn [R.leq model order fst tag] in below;try contradiction.
     eexists;split;[exact below|split;[reflexivity|discriminate]]. }
   destruct parts as [i [range eq]];eapply list_true with(p:=equal(variable fzero)(numeral i)).
   + apply in_map_iff;exists i;split;[reflexivity|apply in_seq;lia].
   + cbn [R.formula_at R.term_at];rewrite numeral_at;exact eq.
 - intro x. assert (cmp:order x(tag(digit k)) \/ order(tag(digit k))x).
   { destruct x as [t prop];destruct t;cbn [order tag fst];auto using Nat.le_ge_cases. }
   destruct cmp as [l|r].
   + eapply list_true;[left;reflexivity|];cbn [R.formula_at R.term_at];rewrite numeral_at;exact l.
   + eapply list_true;[right;left;reflexivity|];cbn [R.formula_at R.term_at];rewrite numeral_at;exact r.
Qed.
End Structure.
Print Assumptions congruent.
Print Assumptions schemes.
