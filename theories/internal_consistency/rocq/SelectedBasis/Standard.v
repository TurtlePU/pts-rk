(** Physical atomic relations on bounded words of a chosen width. The same
    relation bit answers all assignments in a word space. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From Uniform Require Import Language GroundLogic.
From Uniform Require Validation FiniteTable.
From ModelData Require Table.
From ModelTruth Require Algebra AlgebraSeed.
From ModelQuery Require Physical.
From ModelPacking Require Reflection.
From SelectedBasis Require Digits.
From AppendixA Require FiniteCodes.
Module Data := ModelData.Table.
Module A := ModelTruth.AlgebraSeed.
Local Abbreviation D k := (Data.top k).
Local Abbreviation envs k s := (A.count (D k)(S s)).
Local Abbreviation rels k s := (A.relations (D k)(S s)).
Definition bank k s i := match i with
 | 5=>Data.period k | 6=>Data.membership k | 11=>Data.hierarchy k
 | 12=>s | 13=>Digits.period (D k)s | 14=>Digits.data(D k)s
 | _=>A.seed(D k)(S s)i end.
Local Ltac expose := cbn [Validation.holds value set Nat.eqb bank A.seed] in *.
Local Ltac enter i fit := apply Reflection.all_eval;[discriminate|intros i fit].
Local Ltac row := rewrite Validation.row_iff by (first [discriminate|intros;reflexivity]).
Local Ltac put x := apply Reflection.ex_eval;[discriminate|exists x;split].
Local Ltac sizes k s := pose proof(A.counts(D k)(S s)) as [ep rp].
Local Abbreviation pushed k s := (A.pushed (D k)(S s)).
Lemma push_fits k s e x : pushed k s e x<envs k s.
Proof. unfold A.pushed;sizes k s;apply Nat.mod_upper_bound;lia. Qed.
Lemma update k s e x z (env:e<envs k s)(obj:x<=D k)(child:z<envs k s) :
 (exists q, q<=D k /\ x+S(D k)*e=z+S(Nat.pred(envs k s))*q) <-> z=pushed k s e x.
Proof. sizes k s;rewrite Nat.succ_pred_pos by lia;exact(A.update_iff _ _ _ _ _ env obj child). Qed.
Lemma layout k s : Validation.holds(bank k s)Physical.layout.
Proof.
 sizes k s;unfold Physical.layout;split;[cbn;lia|split].
 - unfold Physical.total;enter e env;enter x obj.
   put (pushed k s e x);[change (pushed k s e x<=Nat.pred(envs k s));pose proof(push_fits k s e x);lia|].
   change (exists q,q<=D k /\ x+S(D k)*e=pushed k s e x + S(Nat.pred(envs k s))*q).
   apply update;[change(e<=Nat.pred(envs k s))in env;lia|exact obj|apply push_fits|reflexivity].
 - unfold Physical.pushed;enter e env;enter x obj;enter z child.
   change (e<=Nat.pred(envs k s)) in env; change (z<=Nat.pred(envs k s)) in child;
   change (x<=D k)in obj.
   intros written; change(exists q,q<=D k /\ x+S(D k)*e=z+S(Nat.pred(envs k s))*q) in written.
   apply (proj1(update k s e x z ltac:(lia) obj ltac:(lia))) in written.
   split.
   + unfold Physical.digit;row;change(Validation.entry (Digits.period(D k)s)(Digits.data(D k)s)(FiniteTable.address z 0)x).
     apply Digits.lookup;try lia;subst;apply Digits.pushed_head,obj.
   + unfold Physical.copy;enter i slot;intro next;enter a val.
     cbn [Validation.holds];unfold Physical.digit;repeat row.
     change(Validation.entry (Digits.period(D k)s)(Digits.data(D k)s)(FiniteTable.address e i)a ->
            Validation.entry (Digits.period(D k)s)(Digits.data(D k)s)(FiniteTable.address z(S i))a).
     change(S i<=s) in next;change(a<=D k) in val.
     rewrite !Digits.lookup by lia;subst z;now rewrite Digits.pushed_tail.
Qed.
Definition edge_test k rel x y := match rel with
 | Physical.same=>x=?y | Physical.member=>Data.memberb x y | Physical.hierarchy=>Data.hierb k x y end.
Definition mask k s rel i j := FiniteCodes.mask
 (fun e=>edge_test k rel (Digits.digit(D k)e i)(Digits.digit(D k)e j))(envs k s).
Lemma interpretation k rel (v:nat->nat) a b (pv:v 5=Data.period k)(mv:v 6=Data.membership k)
 (hv:v 11=Data.hierarchy k)(va:v 26=a)(vb:v 27=b)(ia:a<=D k)(ib:b<=D k):
 Validation.holds v (Physical.edge rel (V 26)(V 27)) <-> edge_test k rel a b=true.
Proof.
 destruct rel;cbn [Physical.edge edge_test];[change(v 26 = v 27 <-> (a=?b)=true);rewrite va,vb,Nat.eqb_eq;reflexivity| |].
 all:row;cbn [value];rewrite va,vb,pv.
 - rewrite mv;apply Data.read;now apply Data.top_spec.
 - rewrite hv;apply Data.read;now apply Data.top_spec.
Qed.
Lemma atomic k s rel : Validation.holds(bank k s)(Physical.atomic rel).
Proof.
 sizes k s;unfold Physical.atomic;enter i fi;enter j fj;change(i<=s)in fi;change(j<=s)in fj.
 pose(t:=mask k s rel i j);assert(paid:t<rels k s)by apply A.mask_fits.
 put t;[change(t<=Nat.pred(rels k s));lia|].
 unfold Physical.matching;enter e env;enter a va;enter b vb.
 change(e<=Nat.pred(envs k s))in env;change(a<=D k)in va;change(b<=D k)in vb.
 intros left right;unfold Physical.digit in left,right.
 rewrite Validation.row_iff in left,right by (first [discriminate|intros;reflexivity]).
 change(Validation.entry (Digits.period(D k)s)(Digits.data(D k)s)(FiniteTable.address e i)a)in left.
 change(Validation.entry (Digits.period(D k)s)(Digits.data(D k)s)(FiniteTable.address e j)b)in right.
 apply Digits.lookup in left,right;try lia.
 match goal with |- Validation.holds ?v _ => change(Validation.holds v(Algebra.incidence 21 22)<->
       Validation.holds v(Physical.edge rel(V 26)(V 27))) end.
 match goal with |- _ <-> Validation.holds ?v _ => rewrite(interpretation k rel v a b eq_refl eq_refl eq_refl eq_refl eq_refl va vb) end.
 match goal with |- Validation.holds ?v _ <-> _ => rewrite (A.incidence v (D k)(S s) 21 22 eq_refl eq_refl ltac:(discriminate) ltac:(discriminate)
   paid ltac:(change(e<envs k s);lia)) end.
 change(FiniteCodes.member e t <-> edge_test k rel a b=true).
 unfold t,mask;rewrite FiniteCodes.mask_spec,left,right;assert(e<envs k s)by lia;tauto.
Qed.
Theorem basis k s : Validation.holds(bank k s)Physical.basis.
Proof. split;[apply layout|split;[apply atomic|split;apply atomic]]. Qed.
Print Assumptions layout.
Print Assumptions atomic.
Print Assumptions basis.
