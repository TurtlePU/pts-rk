(** Open a complete deletion bank at the supplied digit. All ten new table
    numbers are bounded, including the private scope and cut donors. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticEquality
 ArithmeticSourceModelWitnesses ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require RawViews.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassCertificateCost Require Rewrite.
From ManuscriptRoundPropagation Require Room Supply.
From ManuscriptSignedSubstitution Require Window.
From ManuscriptDeletionWalk Require Services.
From ManuscriptDeletionConversion Require Bank Case.
From ManuscriptDeletionJoint Require Six.
From ManuscriptDeletionAllocation Require Tables Schedule.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G x y:=(derives G(Le x y)).
Definition paid G v (p:env):=forall i, In i [5;7;9;11;13;15;17;24;27;29]->le G(p i)(Tables.bill v).
Lemma storage G v V H W R L K P a T (r:le G P(Tables.bill v))(t:le G T(Tables.bill v))
 (rows:Tables.chosen G v P a):paid G v(Schedule.params v V H W R L K P a T).
Proof.
 assert(small:forall i,i<8->le G(a i)(Tables.bill v)).
 { intros i h. eapply Tables.bound;[exact(fst(rows i h))|].
   destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];cbn [Tables.level nth];lia. }
 intros i h.
 destruct (Nat.eq_dec i 5)as [->|?];[exact (small 0 ltac:(lia))|].
 destruct (Nat.eq_dec i 7)as [->|?];[exact (small 1 ltac:(lia))|].
 destruct (Nat.eq_dec i 9)as [->|?];[exact (small 2 ltac:(lia))|].
 destruct (Nat.eq_dec i 11)as [->|?];[exact (small 3 ltac:(lia))|].
 destruct (Nat.eq_dec i 13)as [->|?];[exact r|].
 destruct (Nat.eq_dec i 15)as [->|?];[exact (small 4 ltac:(lia))|].
 destruct (Nat.eq_dec i 17)as [->|?];[exact (small 5 ltac:(lia))|].
 destruct (Nat.eq_dec i 24)as [->|?];[exact t|].
 destruct (Nat.eq_dec i 27)as [->|?];[exact (small 6 ltac:(lia))|].
 destruct (Nat.eq_dec i 29)as [->|?];[exact (small 7 ltac:(lia))|].
 exfalso;cbn [In] in h;lia.
Qed.
Lemma ready G v V H W R L K P a T(w:le G W v)(s:le G V v)
 (src:derives G(RawViews.old W R))(old:derives G(TypingProgram.model V R(Succ W)H))
 (raw:derives G(RawViews.old(Room.raw v)P))(rows:Tables.chosen G v P a)
 (trace:derives G(Rewrite.table(Room.six v)T)):
 derives G(Bank.ready(Schedule.params v V H W R L K P a T)).
Proof.
 apply and_intro.
 - exact(Window.funded G v V H W R(a 6)(a 7)(Room.raw v)P(Room.six v)(a 4)(Room.six v)T v Zero
   src old(snd(rows 6 ltac:(lia)))(snd(rows 7 ltac:(lia))) raw(snd(rows 4 ltac:(lia))) trace
   s w(reflexive _ _)(zero _ _)(reflexive _ _)(reflexive _ _)(reflexive _ _)).
 - exact(ArithmeticTermTowerBounds.height_monotone 1122 1280 ltac:(lia) G v).
Qed.
Theorem allocate G v V H W R L K Z (w:le G W v)(s:le G V v)
 (raw:derives G(RawViews.old W R))(six:derives G(TypingProgram.model V R(Succ W)H))
 (labels:derives G(CertificateLabels.model L K))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall P a T,
  let mid:=rn f v in
  let p:=Schedule.params mid(rn f V)(rn f H)(rn f W)(rn f R)(rn f L)(rn f K)P a T in
  paid J mid p->derives J(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1))->
  derives J(Services.fixed p)->derives J(Bank.fees p mid)->derives J(Six.widths p)->
  derives J(Bank.ready p)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Tables.allocate G v);intros J f m P a T fee fresh rows ticket trace.
 pose proof(m _ raw)as src;unfold RawViews.old in src;rewrite ArithmeticCheckerFacts.model_rename in src.
 pose proof(m _ six)as old;rewrite TypingViews.model_ren in old.
 change(derives G(Supply.real Supply.labels L Zero Zero K))in labels.
 pose proof(m _ labels)as lab;rewrite Supply.real_ren in lab.
 apply(use J f m P a T).
 - apply storage;assumption.
 - exact old.
 - apply Schedule.services;first[exact(m _ w)|exact(m _ s)|assumption|exact lab].
 - apply Schedule.fees;[exact(m _ w)|exact(m _ s)].
 - apply Schedule.widths;exact(m _ s).
 - apply ready;first[exact(m _ w)|exact(m _ s)|assumption].
Qed.
Print Assumptions allocate.
