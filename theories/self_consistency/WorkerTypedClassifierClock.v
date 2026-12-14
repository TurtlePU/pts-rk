(** The classifier of a contracted application uses the same post-pass operand
    as its body. Its remaining parallel budget comes from the caller, including
    when that pass first exposes the operator lambda. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Typing DefEq Reduction Inversions Preservation Ranks Confluence AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy RedexRanks.
From PTSrk.SelfConsistency Require Import WorkerBodyLabelledDescent WorkerBodyOriginalLabels WorkerBodyLabelledPass.
Module WorkerTypedClassifierClock.
Import WorkerBodyLabelledDescent.WorkerBodyLabelledDescent WorkerBodyOriginalLabels.WorkerBodyOriginalLabels
 WorkerBodyLabelledPass.WorkerBodyLabelledPass.

Lemma normal_marks {n} (t:Term nat n):forall G l,marks G t l->normal l=normalb t.
Proof.
 induction t as [n s|n A IA B IB|n i|n A IA b Ib|n f If u Iu];
 intros G l M;destruct l as [s'|i' g|a x y|g a x y|g x y];
 cbn [marks] in M;try contradiction;cbn [normal normalb];try reflexivity.
 - destruct M as [_ [_ [X Y]]];rewrite (IA _ _ X),(IB _ _ Y);reflexivity.
 - destruct M as [_ [_ [X Y]]];rewrite (IA _ _ X),(Ib _ _ Y);reflexivity.
 - destruct M as [_ [X Y]];rewrite (If _ _ X),(Iu _ _ Y),<-(shape _ _ _ X).
   destruct (isLambda f),(normalb f),(normalb u);reflexivity.
Qed.

Lemma normal_safe l:normal l=true->forall d,safe d l.
Proof.
 induction l as [s|i g|a x X y Y|g a x X y Y|g x X y Y];
 cbn [normal safe];intros N d;auto;
 repeat rewrite andb_true_iff in N.
 - destruct N as [Nx Ny];auto.
 - destruct N as [Nx Ny];auto.
 - destruct N as [[L Nx] Ny];repeat split;auto;intro E;rewrite E in L;discriminate.
Qed.

(** The old root cap and the two literal child passes pay for the observed
    argument. The recursive function pass covers a freshly exposed lambda. *)
Lemma operand gr h f u F U d:
 ranked gr (application h f u)->safe (S d) (application h f u)->
 pass gr f F->pass gr u U->lambda F=true->safe d U /\ grade U<=d.
Proof.
 intros [RF [RU [price _]]] [SF [SU previous]] PF PU exposed.
 destruct (descent _ _ _ PF d RF SF) as [_ changed].
 destruct (descent _ _ _ PU d RU SU) as [new _];split;[exact new|].
 pose proof (proj2 (transport _ _ _ PU RU)).
 assert (grade f<=S d) by (destruct (lambda f);[apply previous|apply changed];reflexivity || assumption).
 lia.
Qed.

(** A normal source classifier is stamped under its actual binder. Substitution
    preserves the post-pass rank cap even if the substituted operand is a lambda
    or still contains redexes. *)
Theorem at_caller {n} G gr (f u A:Term nat n) B h F U d
 (W:@wf nat RankSorts n G) (C:context G gr)
 (M:marks G (app f u) (application h F U))
 (caller_cap:safe (S d) (application h F U))
 (FT:typ G f (Π A B)) (UT:typ G u A)
 (head:isLambda (greedy f)=true) (NB:normalb B=true):
 exists U' L,pass gr U U' /\ marks G (greedy u) U' /\ grade U'<=d /\
  marks (G&A) B L /\
  marks G (subst B (greedy u)) (replace (single gr U') L) /\
  safe d (replace (single gr U') L) /\ normalb (Greedy.rounds d (subst B (greedy u)))=true.
Proof.
 pose proof (ranks _ _ _ _ W C M) as ranked_caller.
 destruct M as [_ [MF MU]].
 destruct (sweep f G gr F W C MF) as [F' [PF MF']].
 destruct (sweep u G gr U W C MU) as [U' [PU MU']].
 rewrite (shape _ _ _ MF') in head.
 destruct (operand gr h F U F' U' d ranked_caller caller_cap PF PU head) as [SU price].
 destruct (type_is_correct _ _ FT W) as [a TP].
 destruct (Π_inversion RankSorts A _ B TP) as [b [c [z [_ [TA [TB _]]]]]].
 destruct (choose B _ _ (wf_cons b W TA) TB) as [L MB].
 assert (UT':typ G (greedy u) A) by (eapply subject_reduction';[exact UT|exact W|apply greedy_sound]).
 pose proof (selected G gr A B L (greedy u) U' C UT' MB MU') as raw.
 assert (cap:safe d (replace (single gr U') L)).
 { apply safe_replace;[apply normal_safe;rewrite (normal_marks B _ _ MB);exact NB|apply safe_single;assumption]. }
 pose proof (ranks _ _ _ _ W C raw) as ranked_raw.
 destruct (iterate G gr d _ _ W C raw) as [end_stamp [history inspected]].
 exists U',L;repeat (split;[assumption|]).
 rewrite <-(normal_marks _ _ _ inspected);eapply normal_after;eassumption.
Qed.

Lemma product_at_normal_rounds {n} d (t A:Term nat n) B:
 normalb (Greedy.rounds d t)=true -> def_equiv nat n t (Π A B) ->
 exists a b,Greedy.rounds d t=Π a b /\ reduces_to nat n A a /\ reduces_to nat (S n) B b /\
 normalb a=true /\ normalb b=true.
Proof.
 intros N E;apply def_equiv_prop in E;destruct E as [w [tw pw]].
 destruct (step_diamond _ _ _ (rounds_sound d t) tw) as [z [nz wz]].
 assert (I:Greedy.rounds d t=z).
 { destruct nz;[reflexivity|exfalso;eapply normalb_sound;eassumption]. }
 assert (R:reduces_to nat n (Π A B) (Greedy.rounds d t))
   by (rewrite I;eapply rtc_trans;eassumption).
 destruct (rtc_Π_repr _ _ _ R) as [a [b Z]];rewrite Z in R,N.
 destruct (rtc_Π_inversion _ _ _ _ R) as [Ra Rb].
 exists a,b;rewrite Z;cbn [normalb] in N;apply andb_true_iff in N;tauto.
Qed.

Corollary expose {n} G gr (f u A:Term nat n) B h F U d a b
 (W:@wf nat RankSorts n G) (C:context G gr)
 (M:marks G (app f u) (application h F U)) (caller_cap:safe (S d) (application h F U))
 (FT:typ G f (Π A B)) (UT:typ G u A)
 (head:isLambda (greedy f)=true) (NB:normalb B=true)
 (shape:def_equiv nat n (subst B (greedy u)) (Π a b)):
 exists a' b',Greedy.rounds d (subst B (greedy u))=Π a' b' /\
 reduces_to nat n a a' /\ reduces_to nat (S n) b b' /\ normalb a'=true /\ normalb b'=true.
Proof.
 destruct (at_caller G gr f u A B h F U d W C M caller_cap FT UT head NB)
   as (v & l & _ & _ & _ & _ & _ & _ & certified).
 exact (product_at_normal_rounds d _ a b certified shape).
Qed.
End WorkerTypedClassifierClock.
Print Assumptions WorkerTypedClassifierClock.at_caller.
Print Assumptions WorkerTypedClassifierClock.expose.
