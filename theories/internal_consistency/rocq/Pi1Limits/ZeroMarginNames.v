(** In an arbitrary answer-relative H model, omission of one numeral
    bounds the names of all ordinary natural ordinals. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Theories Syntax HSetoidSemantics HStandardNumerals.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery
 RelativeCardSets RelativeCardOrdinals RelativeCardPoint RelativeSumMargin RelativeMatrix.
Unset Implicit Arguments.

Section Names.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation J:=(RelativeR.J B).
Local Abbreviation E:=(RelativeHLogic.eqv B M).
Local Abbreviation R:=(RelativeHLogic.member B M).
Local Abbreviation N:=(RelativeDomain.natural B M).
Local Abbreviation rank:=(RelativeDomain.rank B M).
Local Abbreviation num:=(RelativeSumMargin.numeral B M).
Local Abbreviation digit:=(RelativeSumMargin.digit B M).
Local Abbreviation refl:=(RelativeHLogic.refl B M hm).
Local Abbreviation unique:=(RelativeSumMargin.unique B M hm).
Local Abbreviation next:=(RelativeCardOrdinals.successor B M).

Lemma proper i x y (eq:E x y):num i x -> num i y.
Proof. exact(proj1(RelativeDomain.proper B M hm _ (fun _=>x)(fun _=>y)(fun _=>eq))). Qed.
Lemma zero:J(exists x,num 0 x).
Proof.
 assert(def:RelativeCardSets.definable B M (fun _=>B)).
 { exists(Not(Eq(Var 0)(Var 0))),(fun _=>hs_default M). split;[reflexivity|].
   intro x;change ((E x x->B)<->B);split;[intro h;exact(h(refl x))|tauto]. }
 intro no;apply(RelativeCardSets.separation B M hm (hs_default M) _ def).
 intros[z hz];apply no;exists z;intros x h;exact(proj2(proj1(hz x)h)).
Qed.
Lemma grow k:forall i x,num i x->rank k x->J(exists t,num(i+k)t).
Proof.
 induction k as[|k ih];intros i x name high deny.
 - apply deny;rewrite Nat.add_0_r;now exists x.
 - apply high;intros[y [xy ry]];apply(RelativeCardOrdinals.succ_exists B M hm x y xy).
   intros[s xs];rewrite Nat.add_succ_r,<-Nat.add_succ_l in deny.
   apply(ih(S i)s);[apply digit,RelativeR.unit;exists x;auto| |exact deny].
   exact(RelativeCardOrdinals.succ_rank B M hm k x s xs high).
Qed.
Theorem missing k (absent:(exists t,num k t)->B) x (natural:N x):
 J(exists i,i<k /\ num i x).
Proof.
 intro deny;apply(RelativeSumMargin.peel B M hm k x natural);intros[h|[a [na path]]];[exact(deny h)|].
 apply zero;intros[z nz].
 assert(high:rank k a).
 { pose proof(RelativeSumMargin.chain_rank B M hm k a x path 0 (refl x))as r;now rewrite Nat.add_0_r in r. }
 apply(grow k 0 z nz);[|exact absent].
 apply(RelativeCardOrdinals.rank_subset B M hm k z a);[|exact high].
 intros y yz no;exact(nz y yz).
Qed.
Lemma member n : forall x y,num n y->R x y->J(exists i,i<n /\ num i x).
Proof.
 induction n as [|n ih];intros x y ny xy deny;[exact(ny x xy)|].
 apply(proj1(digit n y)ny);intros[a [na ay]].
 apply(proj1(ay x)xy);intros[eq|xa].
 - apply deny;exists n;split;[lia|apply(proper n a x);[apply RelativeHLogic.sym;assumption|exact na]].
 - apply(ih x a na xa);intros[i [lt ni]];apply deny;exists i;split;[lia|exact ni].
Qed.
Lemma less j : forall i x y,i<j->num i x->num j y->R x y.
Proof.
 induction j as [|j ih];intros i x y lt nx ny;[lia|]. intro deny.
 apply(proj1(digit j y)ny);intros[a [na ay]]. apply(proj2(ay x));[|exact deny].
 apply RelativeR.unit;destruct(Nat.eq_dec i j)as[->|ne].
 - left;apply(unique j x a nx na).
 - right;exact(ih i x a ltac:(lia) nx na).
Qed.
Lemma conflict i j x y (ne:i<>j)(nx:num i x)(ny:num j y)(xy:E x y):B.
Proof.
 destruct(Nat.lt_ge_cases i j)as[l|g].
 - apply(RelativeCardPoint.apart B M hm y);apply(proj1(RelativeHLogic.mem_congr B M hm x y y y xy(refl y)));apply(less j i x y l nx ny).
 - apply(RelativeCardPoint.apart B M hm x);apply(proj2(RelativeHLogic.mem_congr B M hm x y x x xy(refl x)));apply(less i j y x ltac:(lia) ny nx).
Qed.
Lemma below i j x y (nx:num i x)(ny:num j y):
 RelativeMatrix.below B M x y <-> J(i<=j).
Proof.
 split.
 - intros h no;apply h;intros[xy|xy].
   + apply(member j x y ny xy);intros[k [lt nk]];destruct(Nat.eq_dec i k)as[->|ne];[apply no;lia|exact(conflict _ _ _ _ ne nx nk (refl x))].
   + destruct(Nat.eq_dec i j)as[->|ne];[apply no;lia|exact(conflict _ _ _ _ ne nx ny xy)].
 - intros h no;apply h;intro le;apply no;destruct(Nat.eq_dec i j)as[->|ne].
   + right;apply(unique j x y nx ny).
   + left;apply(less j i x y ltac:(lia) nx ny).
Qed.
End Names.
Print Assumptions missing.
Print Assumptions below.
