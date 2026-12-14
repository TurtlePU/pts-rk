(* Exact object-language boundaries and explicit axiom-instance data.
   No theory axiom below is a Rocq assumption: they are syntax accepted by
   the object proof checker.  EA-set/predicate arithmetic have their signatures
   here; their nonlogical axioms and interpretations belong to later stages. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Syntax Hilbert.
Import ListNotations.
Set Implicit Arguments.

Inductive theory : Set := TEA | TH | THFinite | TEASet | TPred.

Definition fn0_ok (T : theory) (f : nat) : bool :=
  match T with TEA => Nat.eqb f 0 | _ => false end.
Definition fn1_ok (T : theory) (f : nat) : bool :=
  match T with
  | TEA | TEASet => Nat.leb f 1
  | TH | THFinite => Nat.eqb f 0
  | TPred => false
  end.
Definition fn2_ok (T : theory) (f : nat) : bool :=
  match T with TEA => Nat.leb f 1 | _ => false end.
Definition rel1_ok (T : theory) (r : nat) : bool :=
  match T with TPred => Nat.eqb r 0 | _ => false end.
Definition rel2_ok (T : theory) (r : nat) : bool :=
  match T with TPred => Nat.leb r 2 | _ => Nat.eqb r 0 end.
Definition rel3_ok (T : theory) (r : nat) : bool :=
  match T with TPred => Nat.leb r 1 | _ => false end.

Fixpoint term_wf (T : theory) (t : term) : bool :=
  match t with
  | Var _ => true
  | Fn0 f => fn0_ok T f
  | Fn1 f a => fn1_ok T f && term_wf T a
  | Fn2 f a b => fn2_ok T f && term_wf T a && term_wf T b
  end.
Fixpoint formula_wf (T : theory) (p : formula) : bool :=
  match p with
  | Eq a b => term_wf T a && term_wf T b
  | Rel1 r a => rel1_ok T r && term_wf T a
  | Rel2 r a b => rel2_ok T r && term_wf T a && term_wf T b
  | Rel3 r a b c => rel3_ok T r && term_wf T a && term_wf T b && term_wf T c
  | Imp p q => formula_wf T p && formula_wf T q
  | Not p | All p => formula_wf T p
  end.

Definition zero := Fn0 0.
Definition succ (a : term) := Fn1 0 a.
Definition exp2 (a : term) := Fn1 1 a.
Definition add (a b : term) := Fn2 0 a b.
Definition mul (a b : term) := Fn2 1 a b.
Definition le (a b : term) := Rel2 0 a b.
Definition mem (a b : term) := Rel2 0 a b.
Definition vh (a : term) := Fn1 0 a.
Definition powerset (a : term) := Fn1 1 a.
Definition one := succ zero.

(* A bounded universal is All (bound(0,t) -> p).  The bound t is
   expressed under the binder and must not contain its variable 0.
   Ex_b p is represented canonically as Not (All_b (Not p)). *)
Inductive bounded : formula -> Prop :=
| B_Eq a b : bounded (Eq a b)
| B_Rel1 r a : bounded (Rel1 r a)
| B_Rel2 r a b : bounded (Rel2 r a b)
| B_Rel3 r a b c : bounded (Rel3 r a b c)
| B_Not p : bounded p -> bounded (Not p)
| B_Imp p q : bounded p -> bounded q -> bounded (Imp p q)
| B_All t p : occurs_term 0 t = false -> bounded p ->
    bounded (All (Imp (Rel2 0 (Var 0) t) p)).

Fixpoint boundedb (p : formula) : bool :=
  match p with
  | Eq _ _ | Rel1 _ _ | Rel2 _ _ _ | Rel3 _ _ _ _ => true
  | Not p => boundedb p
  | Imp p q => boundedb p && boundedb q
  | All (Imp (Rel2 0 (Var 0) t) p) => negb (occurs_term 0 t) && boundedb p
  | All _ => false
  end.

Lemma boundedb_sound p : boundedb p = true -> bounded p.
Proof.
  revert p. fix IH 1. intros p H.
  destruct p as [a b|r a|r a b|r a b c|p q|p|p]; cbn in H.
  - constructor.
  - constructor.
  - constructor.
  - constructor.
  - apply andb_true_iff in H as [Hp Hq]. constructor; now apply IH.
  - constructor. now apply IH.
  - destruct p as [a b|r a|r a b|r a b c|p q|p|p]; try discriminate.
    destruct p as [a b|r a|r a b|r a b c|p q'|p|p]; try discriminate.
    destruct r; try discriminate.
    destruct a as [x|f|f a|f a b']; try discriminate.
    destruct x; try discriminate.
    apply andb_true_iff in H as [Ht Hq].
    apply B_All; [now apply negb_true_iff | now apply IH].
Qed.

Lemma boundedb_complete p : bounded p -> boundedb p = true.
Proof.
  intro H; induction H; cbn; try reflexivity; try assumption;
    try rewrite IHbounded; try rewrite IHbounded1, IHbounded2;
    try rewrite H; reflexivity.
Qed.

Theorem boundedb_correct p : boundedb p = true <-> bounded p.
Proof. split; [apply boundedb_sound|apply boundedb_complete]. Qed.

Definition delta0b (T : theory) (p : formula) := formula_wf T p && boundedb p.
Definition Delta0 (T : theory) (p : formula) := formula_wf T p = true /\ bounded p.
Theorem delta0b_correct T p : delta0b T p = true <-> Delta0 T p.
Proof. unfold delta0b, Delta0; rewrite andb_true_iff, boundedb_correct; reflexivity. Qed.
Definition Delta0EA := Delta0 TEA.
Definition Delta0Set := Delta0 TEASet.

(* Pi1 in explicitly universal-prenex form, with a bounded relational matrix. *)
Fixpoint pi1_matrixb (p : formula) : bool :=
  boundedb p || match p with All q => pi1_matrixb q | _ => false end.
Definition pi1_pred_sentenceb (p : formula) :=
  formula_wf TPred p && closed p && pi1_matrixb p.

Definition subset (a b : term) : formula :=
  All (Imp (mem (Var 0) (ren_term S a)) (mem (Var 0) (ren_term S b))).
Definition empty (a : term) : formula := All (Not (mem (Var 0) (ren_term S a))).
Definition successor (a b : term) : formula :=
  All (Iff (mem (Var 0) (ren_term S b))
    (Or (Eq (Var 0) (ren_term S a)) (mem (Var 0) (ren_term S a)))).
Fixpoint numeral (n : nat) : formula :=
  match n with
  | 0 => empty (Var 0)
  | S k => Ex (And (numeral k) (successor (Var 0) (Var 1)))
  end.

Definition succ_subst (n : nat) : term :=
  match n with 0 => succ (Var 0) | S k => Var (S k) end.
Definition induction_formula (p : formula) : formula :=
  Imp (And (subst0 zero p) (All (Imp p (subst succ_subst p)))) (All p).
Definition separation_formula (a : term) (p : formula) : formula :=
  Ex (All (Iff (mem (Var 0) (Var 1))
    (And (mem (Var 0) (ren_term (fun n => S (S n)) a))
      (ren (up_ren S) p)))).
Definition extensionality_formula (a b : term) : formula :=
  Iff (Eq a b) (All (Iff (mem (Var 0) (ren_term S a))
    (mem (Var 0) (ren_term S b)))).
Definition hierarchy_formula (a b : term) : formula :=
  Iff (mem b (vh a))
    (Ex (And (mem (Var 0) (ren_term S a))
      (subset (ren_term S b) (vh (Var 0))))).

(* Logical axioms use actual capture-avoiding substitution.  Equality is
   logical, with reflexivity, Euclideanness and primitive-symbol congruence. *)
Inductive axiom_tag : Set :=
| LK (p q : formula)
| LS (p q r : formula)
| LC (p q : formula)
| LAllDist (p q : formula)
| LVacuous (p : formula)
| LInstantiate (p : formula) (t : term)
| LEqRefl (a : term)
| LEqEuclid (a b c : term)
| LFn1 (f : nat) (a b : term)
| LFn2 (f : nat) (a b c d : term)
| LRel1 (r : nat) (a b : term)
| LRel2 (r : nat) (a b c d : term)
| LRel3 (r : nat) (a b c d e f : term)
| EABase (index : nat) (a b : term)
| EAInd (p : formula)
| HExt (a b : term)
| HSep (a : term) (p : formula)
| HV (a b : term)
| HNumeral (index : nat).

Definition ea_base_formula (index : nat) (a b : term) : option formula :=
  match index with
  | 1 => Some (Not (Eq (succ a) zero))
  | 2 => Some (Imp (Eq (succ a) (succ b)) (Eq a b))
  | 3 => Some (Eq (add a zero) a)
  | 4 => Some (Eq (add a (succ b)) (succ (add a b)))
  | 5 => Some (Eq (mul a zero) zero)
  | 6 => Some (Eq (mul a (succ b)) (add (mul a b) a))
  | 7 => Some (Eq (exp2 zero) one)
  | 8 => Some (Eq (exp2 (succ a)) (add (exp2 a) (exp2 a)))
  | 9 => Some (Iff (le a zero) (Eq a zero))
  | 10 => Some (Iff (le a (succ b)) (Or (le a b) (Eq a (succ b))))
  | _ => None
  end.

Definition is_ea (T : theory) := match T with TEA => true | _ => false end.
Definition is_h (T : theory) := match T with TH | THFinite => true | _ => false end.
Definition is_hfinite (T : theory) := match T with THFinite => true | _ => false end.
Definition guard (b : bool) (p : formula) := if b then Some p else None.

Lemma guard_some b p q : guard b p = Some q -> b = true /\ p = q.
Proof.
  unfold guard. destruct b; intro E; inversion E; auto.
Qed.

Definition raw_axiom (T : theory) (a : axiom_tag) : option formula :=
  match a with
  | LK p q => Some (Imp p (Imp q p))
  | LS p q r => Some (Imp (Imp p (Imp q r)) (Imp (Imp p q) (Imp p r)))
  | LC p q => Some (Imp (Imp (Not p) (Not q)) (Imp q p))
  | LAllDist p q => Some (Imp (All (Imp p q)) (Imp (All p) (All q)))
  | LVacuous p => Some (Imp p (All (ren S p)))
  | LInstantiate p t => Some (Imp (All p) (subst0 t p))
  | LEqRefl t => Some (Eq t t)
  | LEqEuclid a b c => Some (Imp (Eq a b) (Imp (Eq a c) (Eq b c)))
  | LFn1 f a b => Some (Imp (Eq a b) (Eq (Fn1 f a) (Fn1 f b)))
  | LFn2 f a b c d => Some (Imp (Eq a b) (Imp (Eq c d)
      (Eq (Fn2 f a c) (Fn2 f b d))))
  | LRel1 r a b => Some (Imp (Eq a b) (Iff (Rel1 r a) (Rel1 r b)))
  | LRel2 r a b c d => Some (Imp (Eq a b) (Imp (Eq c d)
      (Iff (Rel2 r a c) (Rel2 r b d))))
  | LRel3 r a b c d e f => Some (Imp (Eq a b) (Imp (Eq c d) (Imp (Eq e f)
      (Iff (Rel3 r a c e) (Rel3 r b d f)))))
  | EABase i a b => if is_ea T then ea_base_formula i a b else None
  | EAInd p => guard (is_ea T && delta0b TEA p) (induction_formula p)
  | HExt a b => guard (is_h T) (extensionality_formula a b)
  | HSep a p => guard (is_h T) (separation_formula a p)
  | HV a b => guard (is_h T) (hierarchy_formula a b)
  | HNumeral n => guard (is_hfinite T) (Ex (numeral n))
  end.

Definition axiom_formula (T : theory) (a : axiom_tag) : option formula :=
  match raw_axiom T a with
  | Some p => guard (formula_wf T p) p
  | None => None
  end.

Definition check_proof (T : theory) (d : proof_data axiom_tag) (p : formula) :=
  check (axiom_formula T) d p.
Definition Provable (T : theory) := derives (axiom_formula T).

Theorem object_checker_sound T d p : check_proof T d p = true -> Provable T p.
Proof. apply check_sound. Qed.
Theorem object_checker_complete T p : Provable T p -> exists d, check_proof T d p = true.
Proof. apply check_complete. Qed.

Theorem accepted_axiom_language T a p :
  axiom_formula T a = Some p -> formula_wf T p = true.
Proof.
  unfold axiom_formula, guard.
  destruct (raw_axiom T a) as [q|]; try discriminate.
  destruct (formula_wf T q) eqn:H; try discriminate.
  intro E; inversion E; subst; assumption.
Qed.

Theorem induction_guard T p q : axiom_formula T (EAInd p) = Some q ->
  T = TEA /\ Delta0EA p /\ q = induction_formula p.
Proof.
  unfold axiom_formula.
  destruct (raw_axiom T (EAInd p)) as [r|] eqn:E; try discriminate.
  intro H. apply guard_some in H as [_ Hrq].
  cbn [raw_axiom] in E. apply guard_some in E as [Hg Hir].
  apply andb_true_iff in Hg as [HT HD].
  split; [destruct T; cbn in HT; congruence|]. split.
  - now apply delta0b_correct in HD.
  - congruence.
Qed.

Theorem numeral_guard T n q : axiom_formula T (HNumeral n) = Some q ->
  T = THFinite /\ q = Ex (numeral n).
Proof.
  unfold axiom_formula.
  destruct (raw_axiom T (HNumeral n)) as [r|] eqn:E; try discriminate.
  intro H. apply guard_some in H as [_ Hrq].
  cbn [raw_axiom] in E. apply guard_some in E as [HT Hnr].
  split; [destruct T; cbn in HT; congruence | congruence].
Qed.

(* Variable operations cannot change which nonlogical symbols occur. *)
Lemma term_wf_ren T rho t : term_wf T (ren_term rho t) = term_wf T t.
Proof.
  induction t; cbn; try reflexivity; now rewrite ?IHt, ?IHt1, ?IHt2.
Qed.

Lemma formula_wf_ren T rho p : formula_wf T (ren rho p) = formula_wf T p.
Proof.
  revert rho. induction p; intro rho; cbn;
    rewrite ?term_wf_ren, ?IHp, ?IHp1, ?IHp2; reflexivity.
Qed.

Lemma term_wf_subst T sigma t :
  (forall x, term_wf T (sigma x) = true) ->
  term_wf T t = true -> term_wf T (subst_term sigma t) = true.
Proof.
  intro Hsigma. induction t; cbn; intro H.
  - apply Hsigma.
  - exact H.
  - apply andb_true_iff in H as [Hf Ht].
    rewrite Hf, IHt; auto.
  - apply andb_true_iff in H as [Hfa Hb].
    apply andb_true_iff in Hfa as [Hf Ha].
    rewrite Hf, IHt1, IHt2; auto.
Qed.

Lemma formula_wf_subst T sigma p :
  (forall x, term_wf T (sigma x) = true) ->
  formula_wf T p = true -> formula_wf T (subst sigma p) = true.
Proof.
  revert sigma.
  induction p as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp];
    intros sigma Hsigma H; cbn in *.
  - apply andb_true_iff in H as [Ha Hb]. apply andb_true_iff.
    split; eapply term_wf_subst; eauto.
  - apply andb_true_iff in H as [Hr Ha]. apply andb_true_iff.
    split; [exact Hr|eapply term_wf_subst; eauto].
  - apply andb_true_iff in H as [Hra Hb].
    apply andb_true_iff in Hra as [Hr Ha].
    apply andb_true_iff. split; [apply andb_true_iff; split|];
      try exact Hr; eapply term_wf_subst; eauto.
  - apply andb_true_iff in H as [Hrab Hc].
    apply andb_true_iff in Hrab as [Hra Hb].
    apply andb_true_iff in Hra as [Hr Ha].
    apply andb_true_iff. split.
    + apply andb_true_iff. split; [apply andb_true_iff; split|];
        try exact Hr; eapply term_wf_subst; eauto.
    + eapply term_wf_subst; eauto.
  - apply andb_true_iff in H as [Hp Hq]. apply andb_true_iff.
    split; [eapply IHp|eapply IHq]; eauto.
  - eapply IHp; eauto.
  - eapply IHp; [|exact H]. intros [|x]; cbn; [reflexivity|].
    rewrite term_wf_ren. apply Hsigma.
Qed.

Theorem provable_language T p : Provable T p -> formula_wf T p = true.
Proof.
  intro H. induction H.
  - eapply accepted_axiom_language; eauto.
  - cbn in IHderives1. apply andb_true_iff in IHderives1 as [_ Hq]. exact Hq.
  - exact IHderives.
Qed.

Theorem accepted_proof_language T d p :
  check_proof T d p = true -> formula_wf T p = true.
Proof. intro H. apply provable_language. eapply object_checker_sound; eauto. Qed.

(* The finite-ordinal scheme produces one-variable H formulas at EVERY
   external natural index.  Closing that variable yields genuine sentences. *)
Theorem numeral_scoped n : scoped 1 (numeral n) = true.
Proof.
  induction n; cbn [numeral empty successor Ex And Iff Or mem ren_term scoped].
  - reflexivity.
  - rewrite (scoped_mono 1 2 (numeral n)); [reflexivity|lia|exact IHn].
Qed.

Theorem numeral_sentence n : closed (Ex (numeral n)) = true.
Proof. exact (numeral_scoped n). Qed.

Theorem numeral_language_TH n : formula_wf TH (numeral n) = true.
Proof.
  induction n; cbn [numeral empty successor Ex And Iff Or mem ren_term formula_wf
    term_wf rel2_ok]; [reflexivity|now rewrite IHn].
Qed.

Theorem numeral_language_THFinite n : formula_wf THFinite (numeral n) = true.
Proof.
  induction n; cbn [numeral empty successor Ex And Iff Or mem ren_term formula_wf
    term_wf rel2_ok]; [reflexivity|now rewrite IHn].
Qed.

Theorem numeral_axiom_accepted n :
  axiom_formula THFinite (HNumeral n) = Some (Ex (numeral n)).
Proof.
  unfold axiom_formula. cbn [raw_axiom is_hfinite guard formula_wf Ex].
  rewrite numeral_language_THFinite. reflexivity.
Qed.

(* Freshness in Separation is enforced by the construction itself.  Index 0
   denotes the selected element z; index 1 denotes the new set y.  Parameters
   of the supplied predicate are shifted above both, so y cannot be captured. *)
Lemma ren_term_avoids rho k t :
  (forall x, rho x <> k) -> occurs_term k (ren_term rho t) = false.
Proof.
  intro H. induction t; cbn.
  - apply Nat.eqb_neq. intro E. apply (H n). now symmetry.
  - reflexivity.
  - exact IHt.
  - now rewrite IHt1, IHt2.
Qed.

Lemma ren_avoids rho k p :
  (forall x, rho x <> k) -> occurs k (ren rho p) = false.
Proof.
  revert rho k.
  induction p as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp];
    intros rho k H; cbn.
  - now rewrite (@ren_term_avoids rho k a H), (@ren_term_avoids rho k b H).
  - now apply ren_term_avoids.
  - now rewrite (@ren_term_avoids rho k a H), (@ren_term_avoids rho k b H).
  - now rewrite (@ren_term_avoids rho k a H), (@ren_term_avoids rho k b H),
      (@ren_term_avoids rho k c H).
  - now rewrite (IHp rho k H), (IHq rho k H).
  - now apply IHp.
  - apply IHp. intros [|x]; cbn; [discriminate|].
    intro E. apply (H x). now injection E.
Qed.

Theorem separation_predicate_fresh p :
  occurs 1 (ren (up_ren S) p) = false.
Proof. apply ren_avoids. intros [|x]; cbn; lia. Qed.

Theorem separation_bound_fresh a :
  occurs_term 0 (ren_term (fun n => S (S n)) a) = false /\
  occurs_term 1 (ren_term (fun n => S (S n)) a) = false.
Proof. split; apply ren_term_avoids; intros x; lia. Qed.

Theorem separation_guard T a p q : axiom_formula T (HSep a p) = Some q ->
  (T = TH \/ T = THFinite) /\ q = separation_formula a p.
Proof.
  unfold axiom_formula.
  destruct (raw_axiom T (HSep a p)) as [r|] eqn:E; try discriminate.
  intro H. apply guard_some in H as [_ Hrq].
  cbn [raw_axiom] in E. apply guard_some in E as [HT Hsr].
  split; [destruct T; cbn in HT; intuition congruence | congruence].
Qed.

Print Assumptions boundedb_correct.
Print Assumptions delta0b_correct.
Print Assumptions object_checker_sound.
Print Assumptions object_checker_complete.
Print Assumptions induction_guard.
Print Assumptions numeral_guard.
Print Assumptions provable_language.
Print Assumptions numeral_scoped.
Print Assumptions numeral_language_THFinite.
Print Assumptions numeral_axiom_accepted.
Print Assumptions separation_predicate_fresh.
Print Assumptions separation_bound_fresh.
