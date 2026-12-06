(** DNE-free soundness of the original EA proof system in the relative H
    cardinal core, including full guarded induction. One pair of actual tags
    serves every proof and every core assignment. *)
From Hw Require Import Theories Syntax Hilbert ProofCode HSetoidSemantics
 EAInterpretation FullNATInterpretation HCardinalBoundedFormulas.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardOrdinals RelativeCardCore
 RelativeCardEntry RelativeCardAlgebra RelativeCardAxioms RelativeCardSchemeTerms RelativeCardSchemeTruth
 RelativeCardSchemeMatrix RelativeCardSchemeAxiom RelativeCardReplay.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation valid := (RelativeCardSchemeTerms.valid B M).
Local Abbreviation holds := (RelativeCardSchemeTruth.holds B M).
Theorem sound l r (cl:core l)(cr:core r)(apart:E l r->B) p (pr:Provable TEA p) v (vv:valid v):holds l r v p.
Proof.
 apply(RelativeCardReplay.from_induction B M hm l r cl cr apart);[|exact pr|exact vv].
 exact(RelativeCardSchemeAxiom.instance B M hm l r cl cr apart).
Qed.
Theorem bounded_sound l r v p (wf:formula_wf TEA p=true)(bd:bounded p)(pr:Provable TEA p)
 (cl:core(hs_term_denote M v l))(cr:core(hs_term_denote M v r))
 (apart:E(hs_term_denote M v l)(hs_term_denote M v r)->B)(vv:valid v):
 RelativeRecovery.interpret B M v(hcf_translate l r p).
Proof.
 apply(proj2(RelativeCardSchemeMatrix.bounded_matrix B M hm _ _ cl cr apart p bd wf l r v vv eq_refl eq_refl)).
 exact(sound _ _ cl cr apart p pr v vv).
Qed.
Definition model_at l r:=forall p,Provable TEA p->forall v,valid v->holds l r v p.
Theorem from_anchor a (ca:core a):
 J(exists l r,core l /\ core r /\ RelativeCardOrdinals.empty_set B M l /\
   (forall x,R x r<->E x l) /\ (E l r->B) /\ model_at l r).
Proof.
 intro no;apply(RelativeCardCore.tags B M hm a ca);intros [l [r [cl [cr [empty [singleton apart]]]]]].
 apply no;exists l,r;split;[exact cl|];split;[exact cr|];split;[exact empty|];split;[exact singleton|].
 split;[exact apart|exact(sound l r cl cr apart)].
Qed.
Theorem from_tuple k (v:hs_valuation M) (positive:0<k)
 (fit:forall i,i<k->forall n,RelativeDomain.margin B M n(v i)):
 J(exists l r,model_at l r /\ valid(RelativeCardEntry.extend M k v l r) /\
  forall p,Provable TEA p->holds l r (RelativeCardEntry.extend M k v l r) p).
Proof.
 assert(env:forall i,i<k->core(v i)).
 { intros i hi;apply(RelativeCardCore.natural_in_core B M hm),(RelativeCardEntry.natural_input B M v i),(fit i hi). }
 intro no;apply(from_anchor(v 0)(env 0 positive));intros [l [r [cl [cr [_ [_ [apart model]]]]]]].
 assert(vv:valid(RelativeCardEntry.extend M k v l r)).
 { intro i;unfold RelativeCardEntry.extend. destruct(Nat.ltb i k)eqn:lt.
   - apply env,PeanoNat.Nat.ltb_lt,lt.
   - destruct(Nat.eqb i k);assumption. }
 apply no;exists l,r;split;[exact model|]. split;[exact vv|intros p pr;exact(model p pr _ vv)].
Qed.
End Objects.
Print Assumptions sound.
Print Assumptions bounded_sound.
Print Assumptions from_tuple.
