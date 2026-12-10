From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Cantor
  Logic.ConstructiveEpsilon Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.Combinatory Require Import MM0FiniteSignature MM0FiniteAxioms MM0NativeSyntax
  MM0SyntaxSoundness MM0HilbertAdequacy CatalogueEconomy.
From PTSrk.MM0Compiler.Reader Require Import Ground.
From PTSrk.MM0Compiler.Forward Require Import Lower.
Import ListNotations MM0FiniteSignature MM0FiniteAxioms MM0NativeSyntax.

(** A total enumeration of finite candidate call lists. The count and the
    expression depth are part of the code, so decoding terminates even on
    arbitrary integers. This is a fallback for erased existence proofs. *)
Section Lists.
Context {X : Type}.
Variable enc : X -> nat.
Variable dec : nat -> X.
Hypothesis cancel : forall x, dec (enc x) = x.
Fixpoint pack (xs : list X) :=
  match xs with [] => 0 | x::rest => Cantor.to_nat (enc x,pack rest) end.
Fixpoint unpack len bits :=
  match len with 0 => [] | S l =>
    let '(h,t) := Cantor.of_nat bits in dec h :: unpack l t end.
Definition list_code xs := Cantor.to_nat (length xs, pack xs).
Definition list_value n := let '(l,k) := Cantor.of_nat n in unpack l k.
Lemma list_cancel xs : list_value (list_code xs) = xs.
Proof.
  unfold list_value,list_code; rewrite Cantor.cancel_of_to.
  induction xs; cbn [length pack unpack]; [reflexivity|].
  now rewrite Cantor.cancel_of_to, cancel, IHxs.
Qed.
End Lists.

Definition pair x y := Cantor.to_nat (x,y).
Definition tag := pair.
Fixpoint raw e :=
  match e with
  | EZ => tag 0 0 | EVar i => tag 1 i | ES x => tag 2 (raw x)
  | EU x => tag 3 (raw x) | EV x => tag 4 (raw x)
  | EApp x y => tag 5 (pair (raw x) (raw y))
  | EPi x y => tag 6 (pair (raw x) (raw y))
  | ELam x y => tag 7 (pair (raw x) (raw y)) | ENil => tag 8 0
  | ECons x y z => tag 9 (pair (raw x) (pair (raw y) (raw z)))
  end.

Fixpoint unraw fuel bits :=
  match fuel with 0 => EZ | S n =>
    let '(op,s) := Cantor.of_nat bits in
    match op with
    | 1 => EVar s | 2 => ES (unraw n s) | 3 => EU (unraw n s) | 4 => EV (unraw n s)
    | 5 | 6 | 7 =>
      let '(x,y) := Cantor.of_nat s in
      (match op with 5 => EApp | 6 => EPi | _ => ELam end) (unraw n x) (unraw n y)
    | 8 => ENil | 9 => let '(x,v) := Cantor.of_nat s in let '(y,z) := Cantor.of_nat v in
      ECons (unraw n x) (unraw n y) (unraw n z)
    | _ => EZ
    end end.

From PTSrk.Combinatory Require MM0GuardedQuantification.
Module Q := MM0GuardedQuantification.MM0GuardedQuantification.
Lemma enough e : forall n, Q.expr_size e <= n -> unraw n (raw e) = e.
Proof.
  induction e; intros [|fuel] H; cbn [Q.expr_size] in H; try lia;
    cbn [raw unraw]; unfold tag,pair; rewrite !Cantor.cancel_of_to;
    f_equal; auto with arith; try (apply IHe1 || apply IHe2 || apply IHe3); lia.
Qed.
Definition expr_code e := pair (Q.expr_size e) (raw e).
Definition expr_value n := let '(fuel,bits) := Cantor.of_nat n in unraw fuel bits.
Lemma expr_cancel e : expr_value (expr_code e) = e.
Proof. unfold expr_value,expr_code,pair; rewrite Cantor.cancel_of_to; apply enough; lia. Qed.

Definition call_code c := pair (Ground.rule_id c)
  (pair (list_code expr_code (Ground.actuals c)) (list_code id (Ground.refs c))).
Definition call_value n := let '(rule,args) := Cantor.of_nat n in
  let '(es,is') := Cantor.of_nat args in
  Ground.Call rule (list_value expr_value es) (list_value id is').
Lemma call_cancel c : call_value (call_code c) = c.
Proof.
  destruct c. unfold call_value,call_code,pair; rewrite !Cantor.cancel_of_to.
  now rewrite (list_cancel _ _ expr_cancel), (list_cancel id id (fun _ => eq_refl)).
Qed.

Definition candidate a n := let '(r,cs) := Cantor.of_nat n in
  Ground.Certificate (selected_rules all_axioms) a (list_value call_value cs) r.
Definition works a n := Ground.replay (Ground.calls (candidate a n)) (Ground.root (candidate a n)) = Some a.
Definition decides a n : {works a n}+{~ works a n}.
Proof.
  unfold works; destruct (Ground.replay _ _) as [b|]; [|right;discriminate].
  destruct (Ground.atom_eq b a); [left|right]; congruence.
Defined.
Lemma candidate_exists a : Ground.verified a -> exists n, works a n.
Proof.
  intros [d]. destruct (Lower.compile _ d) as [p [_ [_ Hp]]].
  exists (pair (Ground.root p) (list_code call_code (Ground.calls p))).
  unfold works,candidate,pair; rewrite Cantor.cancel_of_to; cbn [Ground.calls Ground.root].
  now rewrite (list_cancel _ _ call_cancel).
Qed.

Definition find a (known : Ground.verified a) : Lower.realizes a.
Proof.
  destruct (constructive_indefinite_ground_description_nat (works a) (decides a)
    (candidate_exists a known)) as [n H].
  exists (candidate a n); unfold works in H; unfold candidate in *.
  destruct (Cantor.of_nat n); split; [reflexivity|]. split; [reflexivity|exact H].
Defined.

Definition at_judgment (M A : Term nat 0) := aH (quote_term M) (quote_term A).
Definition certificate_for M A := {p : Ground.certificate |
  Ground.read (Some (at_judgment M A)) p = Some (M,A)}.

Definition export M A (d : CatalogueEconomy.Derives M A) : certificate_for M A :=
  let r := find _ (MM0HilbertAdequacy.catalogue_source_hilbert _ _ d) in
  exist _ (proj1_sig r) (Lower.accepts _ _ r).

Print Assumptions find.
Print Assumptions export.

Theorem certificate_exact M A : inhabited (certificate_for M A) <-> CatalogueEconomy.Derives M A.
Proof.
  split.
  - intros [[p H]]. apply Ground.read_sound in H as [_ [_ [claim [_ [d _]]]]].
    rewrite claim in d. now apply MM0HilbertAdequacy.source_hilbert_exact.
  - intro d. exact (inhabits (export _ _ d)).
Qed.

From PTSrk Require Import Context Typing Ranks.

Definition producer := forall M A, @typ nat RankSorts 0 ε M A -> certificate_for M A.

Theorem forward_obligation : inhabited producer <->
  forall M A, @typ nat RankSorts 0 ε M A -> CatalogueEconomy.Derives M A.
Proof.
  split.
  - intros [run] M A d. apply certificate_exact. exact (inhabits (run M A d)).
  - intro complete. constructor. intros M A d; exact (export M A (complete M A d)).
Qed.
Print Assumptions certificate_exact.
Print Assumptions forward_obligation.
