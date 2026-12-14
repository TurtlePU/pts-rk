(** The finite source query tables are installed after the two history
    graphs. All three initial history judgments use the first 29 slots. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFusedSelectedQueryPolicy ArithmeticFusedSelectedQuery ArithmeticFusedSelectedOperandStart ArithmeticFusedSelectedIndexedSupply
 ArithmeticFusedSelectedLive ArithmeticFusedSelectedQueryStart ArithmeticLiftedPassStorage ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedBookedChart.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation active:=ArithmeticFusedSelectedQueryStart.active. Local Abbreviation stamp:=ArithmeticFusedSelectedLive.exact_stamp.
Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready. Local Abbreviation observer:=ArithmeticFusedSelectedIndexedSupply.observer.
Definition front(p:fs):=map p(seq 0 29).
Definition read(F:list term)(j:nat):=nth j F Zero.
Lemma prefix_eq p v (E:forall j,j<29->p j=v j):front p=front v.
Proof. unfold front;apply map_ext_in;intros j K;apply E;apply in_seq in K;lia. Qed.
Lemma active_front p q d n t g:active p q d n t g=active(read(front p))q d n t g.
Proof. reflexivity. Qed.
Lemma ready_front p q:ready p q=ready(read(front p))q.
Proof. reflexivity. Qed.
Lemma stamp_front p d n t l g h:stamp p d n t l g h=stamp(read(front p))d n t l g h.
Proof. reflexivity. Qed.
Lemma agree base Q U V i:i<29->observer base Q U V i=base i.
Proof. intro lt;unfold observer;rewrite ArithmeticFusedSelectedQueryPolicy.oldest by lia.
 do 29(destruct i as [|i];[reflexivity|]);lia. Qed.
Definition booked p q d n t l g h:=And(ready p q)(And(active p q d n t g)(stamp p d n t l g h)).
Lemma booked_ren p q d n t l g h f:rename_formula f(booked p q d n t l g h)=booked(rr f p)(rr f q)(rn f d)(rn f n)(rn f t)(rn f l)(rn f g)(rn f h).
Proof. unfold booked;cbn[rename_formula];rewrite ArithmeticLiftedPassStorage.ready_ren,ArithmeticFusedSelectedQueryStart.active_ren,ArithmeticFusedSelectedLive.exact_stamp_ren;reflexivity. Qed.
Theorem on_chart G p q d n t l g h J f base Q U V (m:ArithmeticSourceModelWitnesses.extends G J f)(E:forall j,j<29->base j=rn f(p j))(H:derives G(booked p q d n t l g h)):
 derives J(booked(observer base Q U V)(rr f q)(rn f d)(rn f n)(rn f t)(rn f l)(rn f g)(rn f h)).
Proof.
 pose proof(m _ H)as B;rewrite booked_ren in B.
 assert(A:front(observer base Q U V)=front(rr f p))by(apply prefix_eq;intros j lt;rewrite agree by exact lt;apply E;exact lt).
 unfold booked in B|-*;rewrite ready_front,active_front,stamp_front,A;exact B.
Qed.
End ArithmeticDevelopedBookedChart.
Print Assumptions ArithmeticDevelopedBookedChart.on_chart.
