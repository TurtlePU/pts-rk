(** The set model, relation algebra, and ordinal scheme share their scalar
    domain and membership graph. The width of the assignment word is one
    greater than the selected score. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Uniform Require Import Language.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
Import ListNotations FirstOrder FunctionalSyntax.

Definition wire i := match i with
| 0=>1 | 1=>10 | 2=>11 | 3=>12 | 4=>13 | 5=>2 | 6=>3 | 7=>14 | 8=>15 | 9=>18 | 10=>19 | 11=>4 | 12=>0 | 13=>16 | 14=>17 | _=>20+i end.
Lemma apart i j : wire i=wire j -> i=j.
Proof.
 do 15 (destruct i as [|i];[do 15 (destruct j as [|j];[cbv [wire Nat.add];congruence|]);cbv [wire Nat.add];intros;lia|]).
 do 15 (destruct j as [|j];[cbv [wire Nat.add];intros;lia|]);cbv [wire Nat.add];intros;lia.
Qed.
Lemma lookup_eq i j : (wire i =? wire j)=(i=?j).
Proof. destruct(Nat.eqb_spec i j), (Nat.eqb_spec (wire i)(wire j));try reflexivity;congruence || now apply apart in e. Qed.
Fixpoint term_route t := match t with
 | V i=>V(wire i)|N k=>N k|Next u=>Next(term_route u)
 | Plus u v=>Plus(term_route u)(term_route v)|Times u v=>Times(term_route u)(term_route v) end.
Fixpoint route p := match p with
 | Eq u v=>Eq(term_route u)(term_route v)|Le u v=>Le(term_route u)(term_route v)|Bot=>Bot
 | Both a b=>Both(route a)(route b)|Either a b=>Either(route a)(route b)|Arr a b=>Arr(route a)(route b)
 | All i a=>All(wire i)(route a)|Ex i a=>Ex(wire i)(route a) end.
Lemma term_at {n} (e v:nat->term n) t (agree:forall i,e(wire i)=v i):
 tm e(term_route t)=tm v t.
Proof. induction t;cbn [term_route tm];congruence. Qed.
Lemma read p : forall n (e v:nat->term n) (agree:forall i,e(wire i)=v i),
 fm e(route p)=fm v p.
Proof.
 induction p;intros;cbn [route fm];f_equal;auto using term_at.
 all:apply IHp;intro idx;unfold up,set;rewrite lookup_eq;destruct(idx=?i);congruence.
Qed.
