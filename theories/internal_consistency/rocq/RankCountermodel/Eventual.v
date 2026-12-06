(** Any one R deduction uses only finitely many numeral-bound axioms.
    The threshold is chosen before the split, the environment and DNE. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From RankCountermodel Require Split.
Import ListNotations FirstOrder FunctionalSyntax.

Definition dne := forall P : Prop, ~ ~ P -> P.
Definition satisfies N {n} (rho : Fin n -> Split.point) (G : list (formula n)) :=
  forall B, In B G -> Split.sat N rho B.

Lemma sat_ren N {m} (A : formula m) : forall n (f : Fin m -> Fin n) rho orig,
 (forall i, rho (f i) = orig i) -> (Split.sat N rho (frename f A) <-> Split.sat N orig A).
Proof.
 induction A; intros k f rho orig same; cbn [frename Split.sat].
 - now rewrite !(Split.eval_ren N f rho orig _ same).
 - now rewrite !(Split.eval_ren N f rho orig _ same).
 - reflexivity.
 - now rewrite (IHA1 _ _ _ _ same), (IHA2 _ _ _ _ same).
 - now rewrite (IHA1 _ _ _ _ same), (IHA2 _ _ _ _ same).
 - now rewrite (IHA1 _ _ _ _ same), (IHA2 _ _ _ _ same).
 - assert (lifted : forall x i, fin_match x rho (weak f i) = fin_match x orig i).
   { intros x i; dependent elimination i; [reflexivity|apply same]. }
   split; intros h x; apply (IHA _ _ _ _ (lifted x)), h.
 - assert (lifted : forall x i, fin_match x rho (weak f i) = fin_match x orig i).
   { intros x i; dependent elimination i; [reflexivity|apply same]. }
   split; intros [x h]; exists x; apply (IHA _ _ _ _ (lifted x)), h.
Qed.

Lemma eval_sub N {m n} (f : Fin m -> term n) rho orig (same : forall i, Split.eval N rho (f i) = orig i) t :
 Split.eval N rho (tsubst f t) = Split.eval N orig t.
Proof. induction t; cbn [tsubst Split.eval]; congruence. Qed.

Local Lemma lifted_sub N {m n} (f : Fin m -> term n) rho orig (same : forall i, Split.eval N rho (f i) = orig i) x i :
 Split.eval N (fin_match x rho) (lift_sub f i) = fin_match x orig i.
Proof. dependent elimination i; [reflexivity|]. cbn [lift_sub fin_match]. now rewrite Split.lift. Qed.

Lemma sat_sub N {m} (A : formula m) : forall n (f : Fin m -> term n) rho orig,
 (forall i, Split.eval N rho (f i) = orig i) ->
 (Split.sat N rho (fsubst f A) <-> Split.sat N orig A).
Proof.
 induction A; intros k f rho orig same; cbn [fsubst Split.sat].
 - now rewrite !(eval_sub N f rho orig same).
 - now rewrite !(eval_sub N f rho orig same).
 - reflexivity.
 - now rewrite (IHA1 _ _ _ _ same), (IHA2 _ _ _ _ same).
 - now rewrite (IHA1 _ _ _ _ same), (IHA2 _ _ _ _ same).
 - now rewrite (IHA1 _ _ _ _ same), (IHA2 _ _ _ _ same).
 - split; intros h x; apply (IHA _ _ _ _ (lifted_sub N f rho orig same x)), h.
 - split; intros [x h]; exists x; apply (IHA _ _ _ _ (lifted_sub N f rho orig same x)), h.
Qed.

Lemma at_term N {n} (rho : Fin n -> Split.point) A t :
 Split.sat N rho (instantiate A t) <-> Split.sat N (fin_match (Split.eval N rho t) rho) A.
Proof. apply sat_sub. intro i; dependent elimination i; reflexivity. Qed.

Lemma at_fresh N {n} (rho : Fin n -> Split.point) x A :
 Split.sat N (fin_match x rho) (frename fsucc A) <-> Split.sat N rho A.
Proof. apply sat_ren; reflexivity. Qed.

Local Lemma flat_intro N {n} (rho : Fin n -> Split.point) xs A :
 In A xs -> Split.sat N rho A -> Split.sat N rho (flat_disjunction xs).
Proof.
 induction xs as [|B xs ih]; cbn [In flat_disjunction fold_right Split.sat neg]; [contradiction|].
 intros [<-|inside] h no; [contradiction|exact (ih inside h)].
Qed.

Theorem axioms {n} (A : formula n) (ax : axiom A) :
 exists K, forall N, K < N -> forall rho, Split.sat N rho A.
Proof.
 destruct ax.
 - exists 0; intros N _ rho. cbn [Split.sat Split.eval]. now rewrite !Split.num.
 - exists 0; intros N _ rho. cbn [Split.sat Split.eval]. now rewrite !Split.num.
 - exists 0; intros N _ rho. cbn [neg Split.sat]. rewrite !Split.num; unfold Split.canonical; congruence.
 - exists k; intros N after rho x bounded. change (Split.leq N x (Split.eval N (fin_match x rho) (numeral k))) in bounded.
   rewrite Split.num in bounded. destruct x as [i|].
   + change (i <= k) in bounded. eapply flat_intro with (A:=equal (variable fzero) (numeral i)).
     * apply in_map_iff. exists i. split; [reflexivity|apply in_seq; lia].
     * cbn [Split.sat Split.eval fin_match]. now rewrite Split.num.
   + change (N <= k) in bounded; lia.
 - exists 0; intros N _ rho x. destruct (Nat.le_ge_cases (Split.pi N x) k) as [le|ge].
   + eapply flat_intro; [left; reflexivity|]. cbn [Split.sat Split.eval fin_match]. now rewrite Split.num.
   + eapply flat_intro; [right; left; reflexivity|]. cbn [Split.sat Split.eval fin_match]. now rewrite Split.num.
Qed.

Local Definition tail (P : nat -> Prop) := exists K, forall N, K < N -> P N.

Local Lemma one (P Q : nat -> Prop) (p : tail P) (step : forall N, P N -> Q N) : tail Q.
Proof. destruct p as [k p]. exists k. intros N past; exact (step N (p N past)). Qed.

Local Lemma two (P Q R : nat -> Prop) (p : tail P) (q : tail Q)
 (step : forall N, P N -> Q N -> R N) : tail R.
Proof.
 destruct p as [i p], q as [j q]. exists (Nat.max i j).
 intros N past; apply step; [apply p|apply q]; lia.
Qed.

Local Lemma three (P Q R S : nat -> Prop) (p : tail P) (q : tail Q) (r : tail R)
 (step : forall N, P N -> Q N -> R N -> S N) : tail S.
Proof.
 destruct p as [i p], q as [j q], r as [k r]. exists (Nat.max i (Nat.max j k)).
 intros N past; apply step; [apply p|apply q|apply r]; lia.
Qed.

Local Lemma add_fact N {n} (G : list (formula n)) rho A :
 Split.sat N rho A -> satisfies N rho G -> satisfies N rho (A::G).
Proof. intros a ctx B [<-|inside]; [exact a|apply ctx,inside]. Qed.

Local Lemma enter N {n} (G : list (formula n)) rho x :
 satisfies N rho G -> satisfies N (fin_match x rho) (map (frename fsucc) G).
Proof.
 intros ctx B included. apply in_map_iff in included as [A [<- inside]].
 apply at_fresh,ctx,inside.
Qed.

Theorem soundness {n} G (A : formula n) (d : derives G A) :
 exists K, forall N, K < N -> dne -> forall rho, satisfies N rho G -> Split.sat N rho A.
Proof.
 induction d.
 - exists 0; intros N _ _ rho ctx; exact (ctx _ H).
 - destruct (axioms _ H) as [k ax]. exists k; intros N past _ rho _; exact (ax N past rho).
 - eapply one; [exact IHd|]. intros N ih classical rho ctx a. apply ih; [exact classical|now apply add_fact].
 - eapply two; [exact IHd1|exact IHd2|]. intros N fn arg classical rho ctx.
   exact (fn classical rho ctx (arg classical rho ctx)).
 - eapply two; [exact IHd1|exact IHd2|]. intros N left right classical rho ctx.
   exact (conj (left classical rho ctx) (right classical rho ctx)).
 - eapply one; [exact IHd|]. intros N pair classical rho ctx. exact (proj1 (pair classical rho ctx)).
 - eapply one; [exact IHd|]. intros N pair classical rho ctx. exact (proj2 (pair classical rho ctx)).
 - eapply one; [exact IHd|]. intros N ih classical rho ctx; left; exact (ih classical rho ctx).
 - eapply one; [exact IHd|]. intros N ih classical rho ctx; right; exact (ih classical rho ctx).
 - eapply three; [exact IHd1|exact IHd2|exact IHd3|]. intros N either left right classical rho ctx.
   destruct (either classical rho ctx) as [a|b]; [apply left|apply right]; [exact classical|now apply add_fact|exact classical|now apply add_fact].
 - eapply one; [exact IHd|]. intros N ih classical rho ctx x.
   apply (ih classical),enter,ctx.
 - eapply one; [exact IHd|]. intros N ih classical rho ctx.
   apply at_term; exact (ih classical rho ctx (Split.eval N rho t)).
 - eapply one; [exact IHd|]. intros N ih classical rho ctx.
   exists (Split.eval N rho t). apply at_term; exact (ih classical rho ctx).
 - eapply two; [exact IHd1|exact IHd2|]. intros N some body classical rho ctx.
   destruct (some classical rho ctx) as [x a].
   apply (proj1 (at_fresh N rho x B)), (body classical), add_fact; [exact a|now apply enter].
 - eapply one; [exact IHd|]. intros N ih classical rho ctx.
   apply classical; exact (ih classical rho ctx).
 - exists 0; intros; reflexivity.
 - eapply two; [exact IHd1|exact IHd2|]. intros N eq old classical rho ctx.
   pose proof (eq classical rho ctx) as same. cbn [Split.sat] in same.
   apply at_term. rewrite <-same. apply at_term; exact (old classical rho ctx).
Qed.

Corollary refute_closed (A : formula 0) : dne ->
 (forall K, exists N, K < N /\ ~ Split.sat N Split.origin A) -> ~ derives [] A.
Proof.
 intros classical fails d. destruct (soundness [] A d) as [K ok].
 destruct (fails K) as [N [past bad]]. apply bad, (ok N past classical).
 intros B absent; contradiction.
Qed.

Print Assumptions axioms.
Print Assumptions soundness.
Print Assumptions refute_closed.
