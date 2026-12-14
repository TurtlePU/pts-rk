(** Every core cardinal bounded by a natural ordinal has an ordinal
    representative within that bound. The induction fixes the cardinal and
    uses the original EA successor-order split. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Theories Syntax HSetoidSemantics HOrdinalGraphs HSetoidCardinalRelations
 HSetoidCardinalOperations.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery
 RelativeCardCore RelativeCardSets RelativeCardOrdinals RelativeCardZero RelativeCardIdentity
 RelativeCardOrder RelativeCardOrdinalTests RelativeCardScheme RelativeCardSchemeCut.
Import ListNotations.
Unset Implicit Arguments.
Section Objects.
Variable B : Prop.
Variable M : h_setoid_structure.
Variable hm : RelativeRecovery.laws B M.
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation N := (RelativeCardOrdinals.natural_core B M).
Local Abbreviation succ := (RelativeCardOrdinals.successor B M).
Local Abbreviation ord_le := (RelativeCardOrdinalTests.ordinal_le B M).
Local Abbreviation eqc := (RelativeCardZero.equivalent B M).
Local Abbreviation below := (RelativeCardZero.below B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation ext := (hs_extend M).
Local Abbreviation margin := (RelativeDomain.margin B M).
Local Abbreviation core_at := (RelativeCardCore.natural_in_core B M hm).
Local Abbreviation refl := (RelativeHLogic.refl B M hm).
Lemma segment_natural a b (nb:N b)(ab:ord_le a b):N a.
Proof.
 assert(all:forall n,margin n a).
 { intro n;apply RelativeHLogic.stable;intro deny;apply ab;intro part.
   apply deny,(RelativeDomain.lower B M hm n b a);[|exact part].
   apply(proj2(RelativeDomain.at_margin B M n (fun _=>b)));exact(conj(proj1 nb)(proj2 nb n)). }
 split;[exact(proj1(proj1(RelativeDomain.at_margin B M 0(fun _=>a))(all 0)))|
 intro n;exact(proj2(proj1(RelativeDomain.at_margin B M n(fun _=>a))(all n)))].
Qed.
Definition witness a b := J(exists x,ord_le x b /\ eqc a x).
Definition representative_formula :=
 Imp (h_instance hcs_order_template [Var 1;Var 0])
 (Ex (And (Or(mem(Var 0)(Var 1))(Eq(Var 0)(Var 1)))
   (hcs_equinumerous_formula (Var 2)(Var 0)))).
Lemma representative_read v:reads v representative_formula <-> (below(v 1)(v 0)->witness(v 1)(v 0)).
Proof.
 unfold representative_formula,witness. split;intros all low.
 - intro deny;specialize(all (proj2(RelativeCardZero.order_read B M v (Var 1)(Var 0)) low)).
   apply RelativeHLogic.existential in all;apply all;intros[x fields];apply deny;exists x.
   rewrite RelativeHLogic.conjunction,RelativeHLogic.alternative,RelativeCardZero.equiv_read in fields;exact fields.
 - apply RelativeHLogic.existential;intro deny;apply(all (proj1(RelativeCardZero.order_read B M v (Var 1)(Var 0))low)).
   intros[x fields];apply deny;exists x.
   rewrite RelativeHLogic.conjunction,RelativeHLogic.alternative,RelativeCardZero.equiv_read;exact fields.
Qed.
Theorem downward a b (ca:core a)(nb:N b)(low:below a b) :
 J(exists x,N x /\ ord_le x b /\ eqc a x).
Proof.
 assert(all:forall n,N n->reads(ext n(fun _=>a))representative_formula).
 { apply(RelativeCardSchemeCut.nat_induction B M hm representative_formula (fun _=>a) eq_refl).
   - intros e ne ez;apply(proj2(representative_read _));intros le.
     apply RelativeR.unit;exists e;split;[apply RelativeR.unit;right;apply refl|].
     apply(proj2(RelativeCardZero.empty_equiv B M a e ez)),(proj1(RelativeCardZero.empty_order B M a e ez)),le.
   - intros n s nn ns next ih;apply(proj2(representative_read _));intros le deny.
     apply(proj1(RelativeCardOrder.next B M hm a n s ca(core_at n nn)(core_at s ns)next)le).
     intros [old|same].
     + apply(proj1(representative_read _) ih old);intros[x [xn ax]];apply deny;exists x;split;[|exact ax].
       apply RelativeR.unit;left;apply next;intro no;apply xn;intros [member|identical];apply no;auto.
     + apply deny;exists s;split;[apply RelativeR.unit;right;apply refl|exact same]. }
 intro deny;apply(proj1(representative_read _)(all b nb)low);intros[x [xb ax]].
 apply deny;exists x;exact(conj(segment_natural x b nb xb)(conj xb ax)).
Qed.
Theorem successor a b (na:N a)(nb:N b):
 RelativeCardScheme.successor B M a b <-> succ a b.
Proof.
 split.
 - intro card.
   assert(rows:J(exists s,succ a s /\ E s b)).
   { intro deny;apply card;intros[s [next eq]];apply deny;exists s;split;[exact next|].
     assert(ns:N s).
     { split;[exact(RelativeCardOrdinals.succ_nat B M hm a s (proj1 na)next)|
       intro n;exact(RelativeCardOrdinals.succ_rank B M hm n a s next (proj2 na (S n)))]. }
     exact(proj1(RelativeCardOrdinalTests.equality B M hm s b ns nb)eq). }
   intro x;split;intros edge deny;apply rows;intros[s [next same]].
   + apply(proj1(next x));[exact(proj2(RelativeHLogic.mem_congr B M hm x x s b (refl x)same)edge)|exact deny].
   + exact(proj1(RelativeHLogic.mem_congr B M hm x x s b (refl x)same)(proj2(next x)edge)deny).
 - intro next;apply RelativeR.unit;exists b;split;[exact next|apply RelativeCardIdentity.reflexive;[exact hm|apply core_at,nb]].
Qed.
End Objects.
Print Assumptions downward.
Print Assumptions successor.
