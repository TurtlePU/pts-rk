(** Lift validity on the intersection of all natural-ordinal margins to a
    finite checked H proof. The two uses of compactness and proof search
    preserve the original margin, matrix, and H proof checker. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Hilbert Theories CertifiedProofSearch HSetoidSemantics HInterpretation
 RelationalInterpretation FullNATInterpretation HFiniteMarginSemantics HFiniteMarginConsequence.
From CutTransfer Require Transfer.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeMatrix RelativeR RelativeRecovery
 RelativeCompact ExplodingH.
Unset Implicit Arguments.
Module L:=RelativeHLogic. Module D:=RelativeDomain. Module A:=RelativeMatrix.
Definition core k q:=forall B M v,RelativeRecovery.laws B M ->
 (forall i,i<k->forall n,D.margin B M n(v i))->RelativeRecovery.interpret B M v(A.matrix q).
Section Bounds.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation r:=(RelativeRecovery.interpret B M).
Lemma witnesses k n v:r v(hfm_witnesses k n)<->forall i,i<k->D.margin B M n(v i).
Proof.
 induction k as [|k ih].
 - split;[intros _ i le;lia|intros _ x;apply L.refl,hm].
 - cbn [hfm_witnesses];rewrite L.conjunction,ih,(L.at_slot B M (h_nat_minus_template n)
    (h_nat_minus_template_scoped n) (Var k) v).
   split;[intros [small last] i le;destruct(Nat.eq_dec i k)as [->|ne];[exact last|apply small;lia]|].
   intro fit;split;[intros i le;apply fit;lia|apply fit;lia].
Qed.
Lemma prefix n k p v:
 (forall tau,(forall i,i<k->D.margin B M n(tau i))->(forall i,tau(k+i)=v i)->r tau(full_nat_translation n p))->
 r v(full_nat_translation n(hfm_prefix k p)).
Proof.
 revert v;induction k;intros v cover.
 - apply(cover v);[intros i no;lia|reflexivity].
 - intros x hx;apply IHk;intros tau hd tail;apply cover.
   + intros i le;destruct(Nat.eq_dec i k)as [->|ne];[|apply hd;lia].
     specialize(tail 0);rewrite Nat.add_0_r in tail;rewrite tail;exact(proj1(A.scope_margin B M n x v)hx).
   + intro i;replace(S k+i) with(k+S i)by lia;apply tail.
Qed.
Lemma specialize n k p v:
 r v(full_nat_translation n(hfm_prefix k p))->forall tau,(forall i,i<k->D.margin B M n(tau i))->
 (forall i,tau(k+i)=v i)->r tau(full_nat_translation n p).
Proof.
 revert v;induction k;intros v accepted tau fit tail.
 - apply(proj1(RelativeRecovery.interpret_ext B M (full_nat_translation n p)v tau (fun i=>eq_sym(tail i)))),accepted.
 - apply(IHk(hs_extend M(tau k)v)).
   + apply(accepted(tau k));exact(proj2(A.scope_margin B M n (tau k)v)(fit k ltac:(lia))).
   + intros i lt;apply fit;lia.
   + intros [|i];cbn [hs_extend];[now rewrite Nat.add_0_r|replace(k+S i)with(S k+i)by lia;apply tail].
Qed.
End Bounds.

Theorem proof k q (wf:formula_wf TPred q=true)(sc:scoped k q=true)(bd:bounded q)(valid:core k q):
 exists n,Provable TH(full_nat_translation n(hfm_prefix k q)).
Proof.
 assert(conseq:RelativeCompact.consequence (hfm_witnesses k)(A.matrix q)).
 { intros B M v hm all;apply(valid B M v hm);intros i le n;apply(proj1(witnesses B M hm k n v)(all n)i le). }
 assert(lang:formula_wf TH(A.matrix q)=true)
   by(unfold A.matrix;apply hfm_matrix_language;[apply full_nat_interpretation_language|exact wf]).
 destruct(RelativeCompact.compact _ _ (hfm_witnesses_language k)lang conseq)as [n support];exists n.
 destruct(hfm_prefix_shape k q)as [lang_all scope_all].
 apply ExplodingH.completeness.
 - apply full_nat_translation_language;now rewrite lang_all.
 - apply full_nat_translation_scoped;unfold closed;rewrite scope_all,Nat.add_0_r;exact sc.
 - intros B M hm v;apply(prefix B M n k q v);intros tau fit _.
   apply(proj2(A.absolute B M hm q bd n k tau wf sc fit)).
   apply(support B M tau hm);intros i le;apply(proj2(witnesses B M hm k i tau));intros j hj.
   exact(D.monotone B M hm i n(tau j)le(fit j hj)).
Qed.
Theorem exact_core k q (wf:formula_wf TPred q=true)(sc:scoped k q=true)(bd:bounded q):
 core k q <-> exists n,Provable TH(full_nat_translation n(hfm_prefix k q)).
Proof.
 split;[apply proof;assumption|].
 intros [n pr] B M v hm fit.
 pose(w:=fun i=>v(k+i));pose(full:=L.sound B M hm _ pr w).
 pose(all:=specialize B M n k q w full v (fun i le=>fit i le n)(fun _=>eq_refl)).
 apply(proj1(A.absolute B M hm q bd n k v wf sc (fun i le=>fit i le n))),all.
Qed.
Definition family k q (wf:formula_wf TPred q=true)(sc:scoped k q=true)(bd:bounded q)(valid:core k q):
 {n:nat & Transfer.family(full_nat_translation n(hfm_prefix k q))}.
Proof.
 pose(out:=h_margin_proof_search _ (proof k q wf sc bd valid)).
 exists(checked_margin out);exact(@Transfer.from_certificate _ _ (certificate_ok(family_checked out))).
Defined.
Print Assumptions proof.
Print Assumptions exact_core.
Print Assumptions family.
