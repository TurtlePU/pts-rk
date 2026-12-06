(** Specialization of the translated original EA proof on the actual
    ordinal tuple, and on its coordinatewise tagged doubles. The tower
    witnesses and all source-domain tests are produced inside the model. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Theories Syntax Hilbert HSetoidSemantics HFiniteMarginSemantics
 EAInterpretation SuperexponentialCut RelationalInterpretation HOrdinalSuperexponential.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardCore
 RelativeCardValues RelativeCardOrdinals RelativeCardIdentity RelativeCardTerms RelativeCardEntry RelativeCardHilbert
 RelativeCardSchemeTerms RelativeCardSchemeTruth RelativeCardSchemeCut.
Unset Implicit Arguments.
Section Objects.
Variable B : Prop.
Variable M : h_setoid_structure.
Variable hm : RelativeRecovery.laws B M.
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation N := (RelativeCardOrdinals.natural_core B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation ext := (hs_extend M).
Local Abbreviation valid := (RelativeCardSchemeTerms.valid B M).
Variable l r : hs_carrier M.
Variable cl : core l.
Variable cr : core r.
Variable apart : E l r -> B.
Variable certificates : hse_tower_certificates.
Local Abbreviation holds := (RelativeCardSchemeTruth.holds B M l r).
Local Abbreviation sound := (RelativeCardHilbert.sound B M hm l r cl cr apart).
Local Abbreviation doubled := (RelativeCardTerms.binary B M l r 0).
Local Abbreviation extend_valid := (RelativeCardSchemeTerms.extended B M).
Definition translation (two:bool) := if two then ea_double_superexp_translation else ea_superexp_translation.
Definition input (two:bool) x := if two then J(exists a,N a /\ doubled a a x) else N x.
Lemma agree p v w (vv:valid v)(vw:valid w)(at_each:forall i,v i=w i):holds v p -> holds w p.
Proof.
 replace p with (ren (fun i=>i)p) at 1 by (rewrite ren_as_subst;apply subst_id).
 assert(same:forall i,RelativeCardZero.equivalent B M (v i)(w i)).
 { intro i;rewrite <-(at_each i);apply RelativeCardIdentity.reflexive;[exact hm|apply vv]. }
 exact(proj1(RelativeCardSchemeTruth.renaming B M hm l r cl cr apart p (fun i=>i) v w vv vw same)).
Qed.
Lemma specialize two k p v (vv:valid v) :
 (forall i,i<k->input two(v i)) ->
 forall w,valid w -> (forall i,v(k+i)=w i) ->
 holds w (translation two (hfm_prefix k p)) -> holds v (translation two p).
Proof.
 induction k as[|k ih];intros fit w vw tail pr.
 - exact(agree (translation two p) w v vw vv (fun i=>eq_sym(tail i)) pr).
 - set (x:=v k). assert(vx:valid(ext x w))by(apply extend_valid;[apply vv|exact vw]).
   apply(ih (fun i hi=>fit i ltac:(lia)) (ext x w) vx).
   + intros [|i];cbn[hs_extend];[now rewrite Nat.add_0_r|replace(k+S i)with(S k+i)by lia;apply tail].
   + specialize(fit k ltac:(lia));destruct two.
     * apply(pr x (vv k)). apply(RelativeCardSchemeTruth.stable B M l r _ (ext x w)).
       intro no;apply fit;intros[a [na row]]. apply no.
       exact(RelativeCardSchemeCut.doubled B M hm l r cl cr apart certificates (ext x w) vx a na row).
     * apply(pr x (vv k)).
       exact(RelativeCardSchemeCut.single B M hm l r cl cr apart certificates (ext x w) vx fit).
Qed.
Theorem single k p v (pr:Provable TEA(ea_superexp_translation(hfm_prefix k p)))
 (vv:valid v)(fit:forall i,i<k->N(v i)):holds v (ea_superexp_translation p).
Proof.
 apply(specialize false k p v vv fit (fun i=>v(k+i))(fun i=>vv(k+i))(fun _=>eq_refl)).
 apply sound;[exact pr|intro i;apply vv].
Qed.
Theorem double k p v (pr:Provable TEA(ea_double_superexp_translation(hfm_prefix k p)))
 (vv:valid v)(fit:forall i,i<k->input true(v i)):holds v (ea_double_superexp_translation p).
Proof.
 apply(specialize true k p v vv fit (fun i=>v(k+i))(fun i=>vv(k+i))(fun _=>eq_refl)).
 apply sound;[exact pr|intro i;apply vv].
Qed.
Lemma doubles k (v:hs_valuation M) (fit:forall i,i<k->N(v i)):
 J(exists w,valid w /\ forall i,i<k->doubled(v i)(v i)(w i)).
Proof.
 induction k as[|k ih].
 - apply RelativeR.unit;exists(fun _=>l);split;[intro i;exact cl|intros;lia].
 - intro no;apply(ih(fun i hi=>fit i ltac:(lia)));intros[w [vw rows]].
   pose proof(RelativeCardCore.natural_in_core B M hm (v k)(fit k ltac:(lia)))as ck.
   pose (u:=fun _:nat=>v k).
   apply(RelativeCardSchemeTerms.total B M hm l r cl cr u (Fn2 0 (Var 0)(Var 0))(fun _=>ck)).
   intros[z [cz mapped]]. apply mapped;intros[a [b [va [vb add]]]].
   pose proof(RelativeCardValues.binary_move B M hm 0 l r a b (v k)(v k) z
      (RelativeHLogic.sym B M hm _ _ va)(RelativeHLogic.sym B M hm _ _ vb)add)as actual.
   apply no;exists (fun i=>if Nat.eq_dec i k then z else w i);split.
   + intro i;destruct(Nat.eq_dec i k);[exact cz|apply vw].
   + intros i hi;destruct(Nat.eq_dec i k)as[->|diff];[exact actual|apply rows;lia].
Qed.
Theorem doubled_tuple k p v (pr:Provable TEA(ea_double_superexp_translation(hfm_prefix k p)))
 (fit:forall i,i<k->N(v i)):
 J(exists w, valid w /\ (forall i,i<k->doubled(v i)(v i)(w i)) /\ holds w(ea_double_superexp_translation p)).
Proof.
 intro no;apply(doubles k v fit);intros[w [vw rows]];apply no;exists w;split;[exact vw|].
 split;[exact rows|]. apply(double k p w pr vw). intros i hi;apply RelativeR.unit;exists(v i);auto.
Qed.
End Objects.

Definition represented B M two l r a x :=
 if two:bool then RelativeCardTerms.binary B M l r 0 a a x else a=x.
Definition matrix_at B M two k p (v:hs_valuation M) :=
 RelativeR.J B (exists l r w,
    RelativeCardCore.core B M l /\ RelativeCardCore.core B M r /\
    (RelativeHLogic.eqv B M l r -> B) /\ RelativeCardSchemeTerms.valid B M w /\
    (forall i,i<k->represented B M two l r (v i)(w i)) /\
    RelativeCardSchemeTruth.holds B M l r w (translation two p)).
Theorem matrix (certificates:hse_tower_certificates) two k p (pr:Provable TEA(translation two(hfm_prefix k p))) (pos:0<k):
 forall B M (hm:RelativeRecovery.laws B M) (v:hs_valuation M),
 (forall i,i<k->forall n,RelativeDomain.margin B M n (v i)) -> matrix_at B M two k p v.
Proof.
 intros B M hm v fit no.
 assert(inputs:forall i,i<k->RelativeCardOrdinals.natural_core B M(v i))
   by(intros i hi;exact(RelativeCardEntry.natural_input B M v i (fit i hi))).
 apply(RelativeCardCore.tags B M hm (v 0)(RelativeCardCore.natural_in_core B M hm _ (inputs 0 pos))).
 intros[l [r [cl [cr [_ [_ apart]]]]]].
 destruct two.
 - apply(doubled_tuple B M hm l r cl cr apart certificates k p v pr inputs);intros[w [vw [rows read]]].
   apply no;exists l,r,w;exact(conj cl(conj cr(conj apart(conj vw(conj rows read))))).
 - set(w:=RelativeCardEntry.extend M k v l r).
   assert(keep:forall i,i<k->w i=v i)by(intros;apply RelativeCardEntry.preserve;assumption).
   assert(vw:RelativeCardSchemeTerms.valid B M w).
   { intro i;unfold w,RelativeCardEntry.extend;destruct(Nat.ltb i k)eqn:lt.
     - apply RelativeCardCore.natural_in_core;[exact hm|apply inputs,Nat.ltb_lt,lt].
     - destruct(Nat.eqb i k);assumption. }
   apply no;exists l,r,w;split;[exact cl|];split;[exact cr|];split;[exact apart|];split;[exact vw|].
   split;[intros i hi;symmetry;exact(keep i hi)|].
   apply(single B M hm l r cl cr apart certificates k p w pr vw).
   intros i hi;rewrite(keep i hi);exact(inputs i hi).
Qed.
Definition conclusion two phi :=
 exists k p,0<k /\ phi=hfm_prefix k p /\ bounded p /\ formula_wf TPred p=true /\ scoped k p=true /\
 forall B M, RelativeRecovery.laws B M -> forall v,
 (forall i,i<k->forall n,RelativeDomain.margin B M n (v i)) -> matrix_at B M two k p v.
Theorem accepted (certificates:hse_tower_certificates) two phi (ok:pi1_pred_sentenceb phi=true)
 (pr:Provable TEA(translation two phi)):conclusion two phi.
Proof.
 destruct(hfm_accepted_decompose phi ok)as[k [p [pos [-> [bd [wf sc]]]]]].
 exists k,p;split;[exact pos|];split;[reflexivity|];split;[exact bd|];split;[exact wf|].
 split;[exact sc|exact(matrix certificates two k p pr pos)].
Qed.
Print Assumptions accepted.
Print Assumptions single.
Print Assumptions doubled_tuple.
