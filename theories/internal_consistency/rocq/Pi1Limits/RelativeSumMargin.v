(** Peeling an arbitrary natural at a fixed external margin. The sole
    finite size witness is the numeral for twice the margin, shared by
    both output coordinates. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Theories Syntax HSetoidSemantics HInterpretation HStandardNumerals HFullNatGraphs.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery
 RelativeCardOrdinals RelativeCardOrdinalTests.
Unset Implicit Arguments.

Section Margin.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation X := (hs_carrier M).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation ext := (hs_extend M).
Local Abbreviation rank := (RelativeDomain.rank B M).
Local Abbreviation N := (RelativeDomain.natural B M).
Local Abbreviation domain := (RelativeDomain.margin B M).
Local Abbreviation empty_set := (RelativeCardOrdinals.empty_set B M).
Local Abbreviation next := (RelativeCardOrdinals.successor B M).
Local Abbreviation refl := (RelativeHLogic.refl B M hm).
Local Abbreviation edge := (RelativeCardOrdinals.self_in_successor B M hm).
Definition numeral i (x:X) := reads(fun _=>x)(hsn_numeral_template i).
Definition addition a b c := reads(ext a(ext b(fun _=>c))) h_full_nat_add_template.
Lemma digit i x : numeral (S i) x <-> J(exists y,numeral i y /\ next y x).
Proof.
 unfold numeral;cbn [hsn_numeral_template]. rewrite RelativeHLogic.existential.
 apply RelativeR.congr. split;intros[y row];exists y.
 - rewrite RelativeHLogic.conjunction,RelativeCardOrdinals.succ_read in row.
   split;[apply(proj1(RelativeDomain.current B M _ (hsn_numeral_template_scoped i) (ext y(fun _=>x)))),(proj1 row)|exact(proj2 row)].
 - rewrite RelativeHLogic.conjunction,RelativeCardOrdinals.succ_read.
   split;[apply(proj2(RelativeDomain.current B M _ (hsn_numeral_template_scoped i) (ext y(fun _=>x)))),(proj1 row)|exact(proj2 row)].
Qed.
Lemma numeral_natural i : forall x,numeral i x -> N x.
Proof.
 induction i;intros x h;apply(proj1(RelativeDomain.nat_read B M (fun _=>x))).
 apply RelativeHLogic.stable;intro deny;apply deny,(proj2(RelativeDomain.nat_read B M (fun _=>x))).
 exact(RelativeCardOrdinals.empty_nat B M hm x h).
 apply RelativeHLogic.stable;intro deny;apply(proj1(digit i x)h);intros[y [ny step]].
 apply deny,(proj2(RelativeDomain.nat_read B M (fun _=>x))).
 exact(RelativeCardOrdinals.succ_nat B M hm y x (IHi y ny)step).
Qed.
Lemma unique i : forall x y,numeral i x -> numeral i y -> E x y.
Proof.
 induction i;intros x y nx ny.
 - exact(RelativeCardOrdinalTests.empty_equal B M hm x y nx ny).
 - intro deny;apply(proj1(digit i x)nx);intros[p [np px]].
   apply(proj1(digit i y)ny);intros[q [nq qy]].
   exact(RelativeCardOrdinalTests.successors B M hm p q x y px qy (IHi p q np nq) deny).
Qed.

Fixpoint chain n (a x:X) := match n with
 | 0 => a=x
 | S i => J(exists y,chain i a y /\ next y x)
 end.
Lemma rank_stable n x : J(rank n x) -> rank n x.
Proof.
 intros h;apply(proj1(RelativeDomain.rank_read B M n (fun _=>x))),RelativeHLogic.stable.
 intro deny;apply h;intro high;apply deny,(proj2(RelativeDomain.rank_read B M n _)),high.
Qed.
Lemma chain_rank n : forall a x,chain n a x -> forall k,rank k x -> rank(n+k)a.
Proof.
 induction n as[|n ih];intros a x path k high.
 - change (a=x) in path;now subst a.
 - apply rank_stable;intro deny;apply path;intros[y [left right]].
   apply deny;replace(S n+k)with(n+S k)by lia. apply(ih a y left).
   apply RelativeR.unit;exists x;split;[exact(edge y x right)|exact high].
Qed.
Lemma prefix i d : forall t,numeral(i+d)t -> J(exists y,numeral i y /\ chain d y t).
Proof.
 induction d as[|d ih];intros t nt deny.
 - rewrite Nat.add_0_r in nt;apply deny;exists t;split;[exact nt|reflexivity].
 - rewrite Nat.add_succ_r in nt. apply(proj1(digit(i+d)t)nt);intros[s [ns step]].
   apply(ih s ns);intros[y [ny path]]. apply deny;exists y;split;[exact ny|].
   apply RelativeR.unit;exists s;auto.
Qed.
Lemma small i n bound t x (nt:numeral bound t)(nx:numeral i x)(room:i+n<=bound):domain n x.
Proof.
 apply RelativeHLogic.stable;intro deny.
 replace bound with(i+(bound-i))in nt by lia.
 apply(prefix i (bound-i)t nt);intros[y [ny path]].
 pose proof(chain_rank (bound-i)y t path 0 (refl t))as high. rewrite Nat.add_0_r in high.
 assert(dy:domain (bound-i)y).
 { apply(proj2(RelativeDomain.at_margin B M _ _));split;[exact(numeral_natural i y ny)|exact high]. }
 apply deny,(RelativeDomain.lower B M hm n y x (RelativeDomain.monotone B M hm n (bound-i)y ltac:(lia)dy)).
 right;exact(unique i x y nx ny).
Qed.
Lemma peel n : forall x,N x -> J((exists i,i<n /\ numeral i x) \/ (exists a,N a /\ chain n a x)).
Proof.
 induction n as[|n ih];intros x nx deny.
 - apply deny;right;exists x;split;[exact nx|reflexivity].
 - pose proof(proj2 nx x (or_intror(refl x)))as view. apply RelativeHLogic.alternative in view.
   apply view;intros[pred|zero].
   + apply RelativeHLogic.existential in pred. apply pred;intros[y row].
     apply RelativeHLogic.conjunction in row as[_ step]. apply RelativeCardOrdinals.succ_read in step.
     apply(ih y (RelativeDomain.natural_child B M hm x y nx (edge y x step)));intros[[i [short num]]|[a [na path]]].
     * apply deny;left;exists(S i);split;[lia|apply digit,RelativeR.unit;exists y;auto].
     * apply deny;right;exists a;split;[exact na|apply RelativeR.unit;exists y;auto].
   + apply deny;left;exists 0;split;[lia|exact zero].
Qed.

(** Only the introduction directions of the two literal addition laws
    enter the finite construction. *)
Variable add_zero : forall a z,N a->empty_set z->addition a z a.
Variable add_step : forall a b s y x,next b s->addition a b y->next y x->addition a s x.
Lemma chain_add n : forall a b x,N a->numeral n b->chain n a x -> addition a b x.
Proof.
 induction n as[|n ih];intros a b x na nb path.
 - change(a=x)in path;subst x;apply add_zero;assumption.
 - apply RelativeHLogic.stable;intro deny;apply(proj1(digit n b)nb);intros[q [nq qb]].
   apply path;intros[y [rest yx]]. apply deny,(add_step a q b y x qb (ih a q y na nq rest)yx).
Qed.
Theorem decompose n t (nt:numeral(2*n)t) x (nx:N x):
 J(exists a b,domain n a /\ domain n b /\ addition a b x).
Proof.
 intro deny;apply(peel n x nx);intros[[i [short num]]|[a [na path]]].
 - apply(prefix 0 (2*n)t nt);intros[z [nz _]].
   apply deny;exists x,z;split;[exact(small i n (2*n)t x nt num ltac:(lia))|].
   split;[exact(small 0 n (2*n)t z nt nz ltac:(lia))|exact(add_zero x z nx nz)].
 - replace (2*n) with(n+n)in nt by lia. apply(prefix n n t nt);intros[b [nb _]].
   apply deny;exists a,b;split.
   + apply(proj2(RelativeDomain.at_margin B M n _));split;[exact na|].
     rewrite <-Nat.add_0_r at 1;exact(chain_rank n a x path 0 (refl x)).
   + split;[exact(small n n (n+n)t b nt nb ltac:(lia))|exact(chain_add n a b x na nb path)].
Qed.
End Margin.
Print Assumptions peel.
Print Assumptions decompose.
