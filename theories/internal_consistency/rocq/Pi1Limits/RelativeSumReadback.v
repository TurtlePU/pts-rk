(** Specialize a genuine doubly guarded EA proof at a finite tuple of
    independently chosen pairs. Both coordinates of every pair use the
    same tag objects throughout the bounded matrix. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Theories Syntax Hilbert HSetoidSemantics HFiniteMarginSemantics
 EAInterpretation SumInterpretation.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeMatrix
 RelativeCardCore RelativeCardOrdinals RelativeCardEntry RelativeCardTables RelativeCardSchemeTerms
 RelativeCardSchemeTruth RelativeCardHilbert RelativeCardSourceActual RelativeCardSourcePrefix
 RelativeSumCone RelativeSumGuard RelativeSumMatrix RelativeSumActual.
Unset Implicit Arguments.

Section Readback.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation N := (RelativeCardOrdinals.natural_core B M).
Local Abbreviation ext := (hs_extend M).
Local Abbreviation valid := (RelativeCardSchemeTerms.valid B M).
Variables l r:hs_carrier M.
Variables (cl:core l)(cr:core r)(apart:RelativeHLogic.eqv B M l r->B).
Local Abbreviation paired := (RelativeSumMatrix.coordinates B M l r).
Local Abbreviation EA w p := (RelativeCardSchemeTruth.holds B M l r w(ea_double_superexp_translation p)).
Local Abbreviation full := (RelativeCardCore.natural_in_core B M hm).
Local Abbreviation guard := (RelativeSumActual.guarded B M hm l r cl cr apart).

Lemma tuple k v (natural:forall i,i<2*k->N(v i)):
 J(exists w,valid w /\ paired k w v).
Proof.
 induction k as[|k ih].
 - apply RelativeR.unit;exists(fun _=>l);split;[exact(fun _=>cl)|intros i hi;lia].
 - intro deny;apply(ih(fun i hi=>natural i ltac:(lia)));intros[w [vw rows]].
   pose proof(natural (2*k)ltac:(lia))as left.
   pose proof(natural (S(2*k))ltac:(lia))as right.
   apply(RelativeCardTables.coproduct B M hm l r _ _ cl cr (full _ left)(full _ right)).
   intros[c [cc sum]]. apply deny;exists(fun i=>if Nat.eq_dec i k then c else w i);split.
   + intros i;destruct(Nat.eq_dec i k);[exact cc|apply vw].
   + intros i hi;destruct(Nat.eq_dec i k)as[->|diff].
     * exact(conj left(conj right(RelativeSumCone.literal B M hm l r _ _ c cc sum))).
     * apply rows;lia.
Qed.

Lemma prefix k p w v (vw:valid w)(parts:paired k w v):
 forall env,valid env -> (forall i,w(k+i)=env i) -> EA env(hfm_prefix k p) -> EA w p.
Proof.
 induction k as[|k ih];intros env ve tail source.
 - apply(RelativeCardSourcePrefix.agree B M hm l r cl cr apart _ env w ve vw).
   + intro i;symmetry;apply tail.
   + exact source.
 - set(x:=w k). pose proof(RelativeCardSchemeTerms.extended B M env x (vw k) ve)as vx.
   apply(ih(fun i hi=>parts i ltac:(lia))(ext x env)vx).
   + intros[|i];cbn[hs_extend];[now rewrite Nat.add_0_r|replace(k+S i)with(S k+i)by lia;apply tail].
   + apply(source x(vw k)). destruct(parts k ltac:(lia))as[na [nb cap]].
     exact(guard _ _ x na nb (vw k) cap (ext x env) vx eq_refl).
Qed.

Theorem from_hilbert k p (bd:bounded p)(wf:formula_wf TPred p=true)(sc:scoped k p=true)
 (source:Provable TEA(ea_double_superexp_translation(hfm_prefix k p)))
 (atoms:RelativeSumMatrix.atomic_agreement B M l r) v (natural:forall i,i<2*k->N(v i)):
 RelativeRecovery.interpret B M v (RelativeMatrix.matrix(sum_matrix p)).
Proof.
 apply RelativeHLogic.stable;intro deny;apply(tuple k v natural);intros[w [vw parts]].
 apply deny,(proj1(RelativeSumMatrix.correspondence B M hm l r cl cr apart
    RelativeCardSourceActual.tower_certificates RelativeSumActual.sum_certificate atoms p bd k w v wf sc vw parts)).
 apply(prefix k p w v vw parts (fun i=>w(k+i))(fun i=>vw(k+i))(fun _=>eq_refl)).
 exact(RelativeCardHilbert.sound B M hm l r cl cr apart _ source _ (fun i=>vw(k+i))).
Qed.
End Readback.
Print Assumptions tuple.
Print Assumptions from_hilbert.
