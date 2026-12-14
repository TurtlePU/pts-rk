(** Simultaneously strip the unbounded prefix of the source and its pair
    translation. A bounded universal stays inside the matrix. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Theories Syntax Hilbert HSetoidSemantics HInterpretation
 FullNATInterpretation HFiniteMarginSemantics EAInterpretation SumInterpretation.
From Pi1Limits Require RelativeDomain RelativeMatrix RelativeHLogic RelativeR RelativeRecovery
 RelativeCardCore RelativeCardEntry RelativeCardOrdinals RelativeSumReadback RelativeSumMatrix ConstructiveMargin.
Unset Implicit Arguments.

Lemma aligned phi (pi:pi1_matrixb phi=true):exists k p,
 phi=hfm_prefix k p /\ sum_translation phi=hfm_prefix(2*k)(sum_matrix p) /\ bounded p.
Proof.
 revert phi pi;fix recur 1;intros phi pi.
 rewrite sum_translation_unfold;destruct(boundedb phi)eqn:bd.
 - exists 0,phi;split;[reflexivity|split;[reflexivity|exact(boundedb_sound phi bd)]].
 - assert(under:match phi with All q=>pi1_matrixb q|_=>false end=true)
       by(rewrite sum_pi1_matrixb_unfold,bd in pi;exact pi).
   destruct phi as[a b|f a|f a b|f a b c|p q|p|p];try discriminate.
   destruct(recur p under)as[k [q [e [e' bounded_q]]]];exists(S k),q.
   replace(2*S k)with(S(S(2*k)))by lia;cbn [hfm_prefix];now rewrite <-e,<-e'.
Qed.

Definition canonical B M := forall l r,RelativeCardCore.core B M l->RelativeCardCore.core B M r->
 RelativeCardOrdinals.empty_set B M l->
 (forall x,RelativeHLogic.member B M x r <-> RelativeHLogic.eqv B M x l)->
 (RelativeHLogic.eqv B M l r->B)->RelativeSumMatrix.atomic_agreement B M l r.
Definition uniform := forall B M, RelativeRecovery.laws B M->canonical B M.

Theorem compact (atoms:uniform) phi (ok:pi1_pred_sentenceb phi=true)
 (source:Provable TEA(ea_double_superexp_translation phi)):
 exists n,Provable TH(full_nat_translation n(sum_translation phi)).
Proof.
 unfold pi1_pred_sentenceb in ok;repeat rewrite andb_true_iff in ok;destruct ok as[[wf sc] pi].
 destruct(aligned phi pi)as[k [p [src [tgt bd]]]].
 destruct(hfm_prefix_shape k p)as[lang scope];rewrite src,lang in wf.
 unfold closed in sc;rewrite src,scope,Nat.add_0_r in sc.
 assert(pos:0<k)by(destruct k;[exfalso;exact(hfm_no_closed_bounded p bd wf sc)|lia]).
 destruct(proj1(delta0b_correct TPred _)(sum_matrix_delta0 p))as[sw sb].
 rewrite tgt;apply(ConstructiveMargin.proof (2*k) (sum_matrix p) sw (@sum_matrix_scoped p k bd wf sc) sb).
 intros B M v hm fit.
 assert(ns:forall i,i<2*k->RelativeCardOrdinals.natural_core B M(v i))
   by(intros i hi;exact(RelativeCardEntry.natural_input B M v i(fit i hi))).
 apply RelativeHLogic.stable;intro deny.
 apply(RelativeCardCore.tags B M hm (v 0)
     (RelativeCardCore.natural_in_core B M hm _ (ns 0 ltac:(lia)))).
 intros[l [r [cl [cr [empty [one apart]]]]]].
 rewrite src in source.
 exact(deny(RelativeSumReadback.from_hilbert B M hm l r cl cr apart k p bd wf sc source
    (atoms B M hm l r cl cr empty one apart)v ns)).
Qed.
Print Assumptions aligned.
Print Assumptions compact.
