(** Two concrete representations of the numeral sublanguage in functional R.
    Domain zero starts with code 0; the positive domain starts with code 1. *)
From Stdlib Require Import List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Robinson Require FiniteFold ModelDiagram.
From UniformLogic Require Branch.
From UniformTest Require Order Admission.
Import ListNotations FirstOrder FunctionalSyntax.
Module H := Hw.Syntax.
Local Definition read {n} (s : bool) (env : nat -> term n) (t : H.term) :=
  match t with H.Var i => env i | _ => numeral (Order.start s) end.
Local Definition atomic {n} s (env : nat -> term n) p :=
  match p with
  | H.Eq u v => equal (read s env u) (read s env v)
  | H.Rel2 0 u v => Order.member (read s env u) (read s env v)
  | _ => falsity
  end.
Definition interpretation s := Branch.Scheme (fun n => @Order.domain n s) (fun n => @atomic n s).
Local Abbreviation tr s := (Branch.translate (interpretation s)) (only parsing).
Definition push {X} (x : X) (env : nat -> X) i := match i with O => x | S j => env j end.

Local Lemma read_sub {n k} s (env : nat -> term n) (sub : Fin n -> term k) v t
 (E : forall i, tsubst sub (env i) = v i) :
 tsubst sub (read s env t) = read s v t.
Proof. destruct t; cbn [read]; auto using FiniteFold.subst_numeral. Qed.

Local Lemma domain_sub {n k} s (sub : Fin n -> term k) x :
 fsubst sub (Order.domain s x) = Order.domain s (tsubst sub x).
Proof. destruct s; reflexivity. Qed.

Lemma translation_sub p : forall n k s (env : nat -> term n) (sub : Fin n -> term k) v,
 (forall i, tsubst sub (env i) = v i) ->
 fsubst sub (tr s env p) = tr s v p.
Proof.
 induction p; intros ar k s env sub v E; cbn [Branch.translate].
 - cbn [interpretation Branch.atom atomic fsubst]; now rewrite !(read_sub _ _ _ _ _ E).
 - reflexivity.
 - destruct n; [|reflexivity]. cbn [interpretation Branch.atom atomic Order.member neg fsubst].
   now rewrite !(read_sub _ _ _ _ _ E).
 - reflexivity.
 - cbn [fsubst]. now rewrite IHp1 with (v:=v), IHp2 with (v:=v).
 - cbn [neg fsubst]. now rewrite IHp with (v:=v).
 - cbn [fsubst]. f_equal. f_equal.
   + destruct s; reflexivity.
   + apply IHp. intros [|i]; [reflexivity|]. cbn [Branch.bind].
     now rewrite ModelDiagram.lift_term,E.
Qed.

Lemma ex_at {n} s G (env : nat -> term n) p t :
 derives G (Order.domain s t) -> derives G (tr s (push t env) p) ->
 derives G (tr s env (H.Ex p)).
Proof.
 intros dt P. apply implication_intro.
 pose proof (universal_elim _ _ _ t (Branch.here G
   (universal (implication (Order.domain s (variable fzero))
     (neg (tr s (Branch.bind env) p)))))) as opened.
 unfold instantiate in opened; cbn [fsubst neg] in opened. rewrite domain_sub in opened.
 assert (E : forall i, tsubst (fin_match t variable) (Branch.bind env i) = push t env i)
   by (intros [|i]; [reflexivity|apply FiniteFold.instance_shift_term]).
 rewrite (translation_sub _ _ _ _ _ _ _ E) in opened.
 eapply implication_elim; [eapply implication_elim; [exact opened|now apply Branch.under]|now apply Branch.under].
Qed.

Local Lemma both {n} G (A B : formula n) : derives G A -> derives G B ->
 derives G (neg (implication A (neg B))).
Proof.
 intros L R. apply implication_intro. eapply implication_elim with (A:=B); [|apply Branch.under; exact R].
 eapply implication_elim; [apply Branch.here|apply Branch.under; exact L].
Qed.

Local Lemma successor_row {n} s G (env : nat -> term n) i
 (low : env 0 = numeral i) (high : env 1 = numeral (S i)) :
 derives G (tr s env (Theories.successor (H.Var 0) (H.Var 1))).
Proof.
 apply universal_intro, implication_intro. unfold Theories.successor,H.Iff,H.And,H.Or.
 cbn [Theories.mem H.ren_term Branch.translate interpretation Branch.atom Branch.bind atomic read].
 rewrite low,high,!FiniteFold.rename_numeral. apply both.
 - apply implication_intro. eapply disjunction_elim;
   [apply Order.before_successor,Branch.here| |].
   + apply implication_intro,source_ex_falso. eapply implication_elim; [apply Branch.here|apply Branch.under,Branch.here].
   + apply implication_intro,Branch.under,Branch.here.
 - apply implication_intro,Order.into_successor.
   apply (Branch.cases _ (equal (variable fzero) (numeral i))).
   + apply disjunction_left,Branch.here.
   + apply disjunction_right. eapply implication_elim; [apply Branch.under,Branch.here|apply Branch.here].
Qed.

Theorem name i : forall n s G (env : nat -> term n),
 env 0 = numeral (i + Order.start s) -> derives G (tr s env (Theories.numeral i)).
Proof.
 induction i as [|i IH]; intros n s G env named.
 - apply universal_intro,implication_intro. cbn [Branch.translate interpretation Branch.atom
     Theories.numeral Theories.empty Theories.mem H.ren_term Branch.bind atomic read].
   rewrite named, FiniteFold.rename_numeral. apply Order.first_empty,Branch.here.
 - apply (ex_at s G env _ (numeral (i + Order.start s))); [apply Order.domain_name|].
   apply both; [apply IH; reflexivity|]. apply (successor_row _ _ _ (i + Order.start s));
    [reflexivity|exact named].
Qed.

Theorem admits {n} s G (env : nat -> term n) i :
 derives G (tr s env (Admission.admitted i)).
Proof. apply (ex_at s G env _ (numeral (i + Order.start s)));
 [apply Order.domain_name|apply name; reflexivity]. Qed.
Print Assumptions name.
Print Assumptions admits.
