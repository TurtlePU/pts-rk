(** Bounded least search permits open parameters. Clearing a bit at a
    numeral code preserves every other positive row, including symbolic indices. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From AppendixA Require FiniteCodes.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From Uniform Require Standard.
From ModelSelection Require Search.
From RankWitness Require StandardBits.
From RankExt Require Bits.
From RankSep Require Import Rules Edges.
From RankMeet Require Import Rows Least.
Import FirstOrder FunctionalSyntax ListNotations.
Lemma bounded_cases {n} G (e:nat->term n) i m P (le:derives G(less_equal(e i)(numeral m)))
 (go:forall j,j<=m->derives G(read window(set e i(numeral j))P)):derives G(read window e P).
Proof. rewrite <-(self window e i P),<-instance;apply(bound_instance G m);[exact le|intros;rewrite instance;auto]. Qed.
Lemma drop x i (hit:Nat.testbit x i=true):Nat.clearbit x i<x.
Proof. assert(le:Nat.clearbit x i<=x).
 { apply FiniteCodes.subset_le;unfold FiniteCodes.subset,FiniteCodes.member;intros j h.
   destruct(Nat.eq_dec i j)as[->|ne];[rewrite Nat.clearbit_eq in h;discriminate|now rewrite Nat.clearbit_neq in h]. }
 assert(ne:Nat.clearbit x i<>x)by(intro E;pose proof(Nat.clearbit_eq x i)as D;rewrite E,hit in D;discriminate).
 lia. Qed.
Definition retain_one:=imp(no(bin Id(V 9)(V 6)))(imp(digit 9 4)(digit 9 10)).
Lemma retain {n} G (e:nat->term n) x i (xx:e 4=numeral x)(ii:e 6=numeral i)
 (yy:e 10=numeral(Nat.clearbit x i)):derives G(read window e retention).
Proof.
 apply universal_intro,implication_intro,implication_intro.
 pose(f:=up e 9).
 match goal with |-derives (?M::?N::?J)_=>pose(D:=M::N::J);pose proof(here_rule(N::J)M)as b;pose(ap:=under _ _ M(here_rule J N))end.
 assert(eq4:f 4=numeral x)by(change(trename fsucc(e 4)=numeral x);rewrite xx,rename_numeral;reflexivity).
 assert(eq6:f 6=numeral i)by(change(trename fsucc(e 6)=numeral i);rewrite ii,rename_numeral;reflexivity).
 assert(eq10:f 10=numeral(Nat.clearbit x i))by(change(trename fsucc(e 10)=numeral (Nat.clearbit x i));rewrite yy,rename_numeral;reflexivity).
 change(derives D(HierarchyTest.Graphs.bit(f 9)(f 4)))in b.
 rewrite eq4 in b.
 pose(bound:=Rows.index D (f 9)(numeral x)(Standard.all_standard _ D x)b).
 apply (bound_cases D x (f 9));[exact bound|intros j fit].
 match goal with |-derives (?E::_)_=>pose(eq:=here_rule D E)end.
 change(derives (equal(f 9)(numeral j)::D) (HierarchyTest.Graphs.bit(f 9)(f 10)));rewrite eq10.
 apply(move_bit _ (numeral j)(f 9) _ (eq_sym_rule _ _ _ eq)).
 destruct(Nat.eq_dec i j)as[<-|different].
 - apply source_ex_falso;eapply implication_elim;[apply under;exact ap|change(derives (equal(f 9)(numeral i)::D) (equal(f 9)(f 6)));rewrite eq6;exact eq].
 - destruct(Nat.testbit x j)eqn:present.
   + apply StandardBits.bit_ground;unfold FiniteCodes.member;now rewrite Nat.clearbit_neq.
   + apply source_ex_falso;eapply implication_elim;[apply(Bits.absent _ j x);unfold FiniteCodes.member;congruence|].
     apply(move_bit _ (f 9)(numeral j) _ eq);apply under;exact b.
Qed.
Definition one:=imp(digit 6 4)(ex 10 smaller).
Lemma at_bit {n} G (e:nat->term n) x i (xx:e 4=numeral x)(ii:e 6=numeral i):
 derives G(read window e one).
Proof.
 apply implication_intro;destruct(Nat.testbit x i)eqn:E.
 - set(y:=Nat.clearbit x i);assert(lt:y<x)by(apply drop,E).
   apply(ex_at window _ e 10 smaller(numeral y)),conjunction_intro.
   + match goal with |-derives ?J _=>change(derives J(less_equal(numeral y)(e 4)))end;rewrite xx;apply numeral_order;lia.
   + apply conjunction_intro;[match goal with |-derives ?J _=>change(derives J(neg(less_equal(e 4)(numeral y))))end;rewrite xx;apply above_bound;lia|].
     apply(retain _ _ x i);[exact xx|exact ii|reflexivity].
 - apply source_ex_falso;eapply implication_elim;[apply(Bits.absent _ i x);unfold FiniteCodes.member;congruence|].
   rewrite <-ii,<-xx;apply here_rule.
Qed.
Lemma at_number {n} G (e:nat->term n) x (xx:e 4=numeral x):derives G(read window e(all 6 one)).
Proof.
 apply universal_intro,implication_intro.
 pose(f:=up e 6).
 assert(eq4:f 4=numeral x)by(change(trename fsucc(e 4)=numeral x);rewrite xx,rename_numeral;reflexivity).
 match goal with |-derives (?M::?J)_=>pose(D:=M::J);pose proof(here_rule J M)as b end.
 change(derives D(HierarchyTest.Graphs.bit(f 6)(f 4)))in b.
 rewrite eq4 in b.
 refine(implication_elim _ _ _ _ _ (here_rule _ _)).
 change(derives D(read window f one)).
 apply(bounded_cases _ f 6 x one);[exact(Rows.index _ _ _ (Standard.all_standard _ _ x)b)|].
 intros j fit;apply(at_bit _ _ x j);[exact eq4|reflexivity].
Qed.
Theorem deletion_standard {n} G (e:nat->term n) a (base:e 2=numeral a):derives G(read window e deletion).
Proof. apply universal_intro,implication_intro. pose(f:=up e 4).
 match goal with |-derives (?M::?J)_=>pose(D:=M::J);pose proof(here_rule J M)as bound end.
 apply(bounded_cases D f 4 a (all 6 one)).
 - change(derives D(less_equal(f 4)(trename fsucc(e 2))))in bound;now rewrite base,rename_numeral in bound.
 - intros;apply(at_number _ _ j);reflexivity.
Qed.
Print Assumptions deletion_standard.
Lemma feasible {n} G (e:nat->term n):derives G(read window(set e 4(e 2))(cover 4)).
Proof. apply universal_intro,implication_intro;apply(conjunction_left _ _ _ _ (here_rule _ _)). Qed.
Local Lemma lift_twice {n m}(f:Fin n->Fin m)(t:term n):trename (Syntax.weak f)(trename fsucc t)=trename fsucc(trename f t).
Proof. induction t;cbn;congruence. Qed.
Local Definition mask_cover {n}(a b x:term n):=universal(implication
 (conjunction(HierarchyTest.Graphs.bit(variable fzero)(trename fsucc a))
 (HierarchyTest.Graphs.bit(variable fzero)(trename fsucc b)))
 (HierarchyTest.Graphs.bit(variable fzero)(trename fsucc x))).
Lemma winner_search {n} (e:nat->term n):read window e winner=
 Search.found Search.least (read window(up e 4)(cover 4))(e 2).
Proof.
 unfold Search.found,Search.body,ModelSelection.SearchBounded.all_bounded.
 assert(E:read window(up(up e 4)10)(cover 10)=frename (Syntax.weak fsucc)(read window(up e 4)(cover 4))).
 { rewrite raised with(z:=fun j=>trename (Syntax.weak fsucc)(up e 4 j)) by reflexivity.
   change(mask_cover(trename fsucc(trename fsucc(e 2)))(trename fsucc(trename fsucc(e 0)))(variable fzero)=
    mask_cover(trename (Syntax.weak fsucc)(trename fsucc(e 2)))(trename (Syntax.weak fsucc)(trename fsucc(e 0)))(variable fzero)).
   now rewrite !lift_twice. }
 now rewrite <-E.
Qed.
Theorem winner_standard {n} G (e:nat->term n) a (base:e 2=numeral a):derives G(read window e winner).
Proof. rewrite winner_search,base;apply(Search.from_candidate _ _ _ _ (e 2)).
 - rewrite base;apply numeral_order;lia.
 - rewrite instance;apply feasible.
Qed.
Print Assumptions winner_standard.
