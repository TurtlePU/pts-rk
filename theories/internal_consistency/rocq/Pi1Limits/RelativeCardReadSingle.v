(** Single-S Hilbert forward transfer. Graph agreement is only required for
    the empty and singleton tags produced by the actual model. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Theories Syntax Hilbert HSetoidSemantics HInterpretation
 FullNATInterpretation EAInterpretation HFiniteMarginSemantics HOrdinalSuperexponential
 CertifiedProofSearch.
From CutTransfer Require Transfer.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeMatrix
 ConstructiveMargin RelativeCardCore RelativeCardEntry RelativeCardOrdinals RelativeCardSchemeTerms
 RelativeCardSchemeTruth RelativeCardSourcePrefix RelativeCardReadAtoms RelativeCardReadMatrix.
Unset Implicit Arguments.

Section Model.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation valid := (RelativeCardSchemeTerms.valid B M).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Definition canonical_graphs :=
 forall l r,core l->core r->RelativeCardOrdinals.empty_set B M l->
 (forall x,R x r <-> E x l)->(E l r->B)->RelativeCardReadAtoms.graphs B M l r.
Variable cert : hse_tower_certificates.

Lemma at_tuple k p (v w:hs_valuation M) l r (cl:core l)(cr:core r)(apart:E l r->B)
 (graphs:RelativeCardReadAtoms.graphs B M l r) (wf:formula_wf TPred p=true)
 (sc:scoped k p=true)(bd:bounded p)(vw:valid w)
 (same:forall i,i<k->v i=w i)(fit:forall i,i<k->forall n,RelativeDomain.margin B M n(v i))
 (source:RelativeCardSchemeTruth.holds B M l r w(ea_superexp_translation p)):
 reads v(RelativeMatrix.matrix p).
Proof.
 assert(natural:RelativeCardReadMatrix.fit B M k w).
 { intros i hi;rewrite <-(same i hi);exact(RelativeCardEntry.natural_input B M v i (fit i hi)). }
 apply(proj1(RelativeHLogic.ext B M (RelativeMatrix.matrix p) k
   (hfm_matrix_scoped _ _ k (full_nat_interpretation_scoped 0)sc) w v
   (fun i hi=>eq_sym(same i hi)))).
 exact(proj1(RelativeCardReadMatrix.correspondence B M hm l r cl cr apart graphs cert
   p bd k w wf sc vw natural)source).
Qed.

Theorem from_hilbert k p (wf:formula_wf TPred p=true)(sc:scoped k p=true)
 (bd:bounded p)(pos:0<k)(source:Provable TEA(ea_superexp_translation(hfm_prefix k p)))
 (graphs:canonical_graphs) (v:hs_valuation M)
 (fit:forall i,i<k->forall n,RelativeDomain.margin B M n(v i)):
 reads v(RelativeMatrix.matrix p).
Proof.
 assert(ns:forall i,i<k->RelativeCardOrdinals.natural_core B M(v i))
   by(intros i hi;exact(RelativeCardEntry.natural_input B M v i(fit i hi))).
 apply RelativeHLogic.stable;intro deny.
 apply(RelativeCardCore.tags B M hm (v 0)(RelativeCardCore.natural_in_core B M hm _ (ns 0 pos))).
 intros[l [r [cl [cr [empty [one apart]]]]]].
 pose(w:=RelativeCardEntry.extend M k v l r).
 assert(keep:forall i,i<k->v i=w i)by(intros;symmetry;apply RelativeCardEntry.preserve;assumption).
 assert(vw:valid w).
 { intro i;unfold w,RelativeCardEntry.extend. destruct(Nat.ltb i k)eqn:lt.
   - apply RelativeCardCore.natural_in_core;[exact hm|apply ns,Nat.ltb_lt,lt].
   - destruct(Nat.eqb i k);assumption. }
 apply deny,(at_tuple k p v w l r cl cr apart (graphs l r cl cr empty one apart)wf sc bd vw keep fit).
 apply(RelativeCardSourcePrefix.single B M hm l r cl cr apart cert k p w source vw).
 intros i hi;rewrite <-(keep i hi);apply ns,hi.
Qed.
End Model.

Definition uniform_graphs := forall B M, RelativeRecovery.laws B M -> canonical_graphs B M.
Theorem forward (cert:hse_tower_certificates)(graphs:uniform_graphs) phi
 (accepted:pi1_pred_sentenceb phi=true)(source:Provable TEA(ea_superexp_translation phi)):
 exists n,Provable TH(full_nat_translation n phi).
Proof.
 destruct(hfm_accepted_decompose phi accepted)as[k [p [pos [-> [bd [wf sc]]]]]].
 apply(ConstructiveMargin.proof k p wf sc bd). intros B M v hm.
 exact(from_hilbert B M hm cert k p wf sc bd pos source (graphs B M hm) v).
Qed.
Definition family (cert:hse_tower_certificates)(graphs:uniform_graphs) phi
 (accepted:pi1_pred_sentenceb phi=true)(source:Provable TEA(ea_superexp_translation phi)):
 {n:nat & Transfer.family(full_nat_translation n phi)}.
Proof.
 pose(out:=h_margin_proof_search (fun n=>full_nat_translation n phi) (forward cert graphs phi accepted source)).
 exists(checked_margin out);exact(@Transfer.from_certificate _ _ (certificate_ok(family_checked out))).
Defined.
Print Assumptions from_hilbert.
Print Assumptions forward.
Print Assumptions family.
