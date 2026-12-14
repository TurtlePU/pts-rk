From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Cantor Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import -(notations) Context.
From PTSrk.Combinatory Require Import MM0NativeSyntax.
Import ListNotations.

(** Standard-natural-number interpretation of the literal codes in
    upstream/peano.mm1 and PTSUniverseFragment.mm1.  This is a serialization
    theorem, not a soundness theorem for PA or an interpretation of its proof
    language.  In particular no native typing premise enters the decoder. *)
Module MM0ArithmeticSyntax.
Module Q := MM0NativeSyntax.MM0NativeSyntax.

Definition pair (a b : nat) := Cantor.to_nat (a,b).
Definition first n := fst (Cantor.of_nat n).
Definition second n := snd (Cantor.of_nat n).
Definition cons a b := S (pair a b).
Definition head n := first (n - 1).
Definition tail n := second (n - 1).

Theorem pair_literal a b : pair a b = (a+b) * S (a+b) / 2 + b.
Proof. unfold pair; rewrite Cantor.to_nat_spec2, (Nat.add_comm b a); apply Nat.add_comm. Qed.
Theorem first_pair a b : first (pair a b) = a.
Proof. unfold first, pair; now rewrite Cantor.cancel_of_to. Qed.
Theorem second_pair a b : second (pair a b) = b.
Proof. unfold second, pair; now rewrite Cantor.cancel_of_to. Qed.
Theorem pair_eta n : pair (first n) (second n) = n.
Proof. unfold pair, first, second; rewrite <- surjective_pairing; apply Cantor.cancel_to_of. Qed.
Theorem cons_injective a b c d : cons a b = cons c d -> a=c /\ b=d.
Proof. unfold cons; intro H; apply Nat.succ_inj in H;
  pose proof (Cantor.to_nat_inj (a,b) (c,d) H) as E; inversion E; auto. Qed.
Theorem head_cons a b : head (cons a b) = a.
Proof. unfold head, cons; rewrite Nat.sub_1_r; apply first_pair. Qed.
Theorem tail_cons a b : tail (cons a b) = b.
Proof. unfold tail, cons; rewrite Nat.sub_1_r; apply second_pair. Qed.
Lemma cons_fields_lt a b : a < cons a b /\ b < cons a b.
Proof. pose proof (Cantor.to_nat_non_decreasing a b); unfold cons, pair; lia. Qed.
Lemma tail_lt n : 0 < n -> tail n < n.
Proof.
  intros H; assert (E : cons (head n) (tail n) = n).
  { unfold cons, head, tail; rewrite pair_eta; lia. }
  pose proof (cons_fields_lt (head n) (tail n)); lia.
Qed.

Fixpoint list_code (xs : list nat) :=
  match xs with [] => 0 | x::xs => cons x (list_code xs) end.
Fixpoint list_decode_fuel fuel n : list nat :=
  match fuel,n with
  | S k,S m => head (S m) :: list_decode_fuel k (tail (S m))
  | _,_ => []
  end.
Definition list_decode n := list_decode_fuel n n.

Lemma list_decode_fuel_exact xs fuel : list_code xs <= fuel ->
  list_decode_fuel fuel (list_code xs) = xs.
Proof.
  revert fuel; induction xs as [|a xs IH]; intros fuel H.
  - destruct fuel; reflexivity.
  - destruct fuel as [|fuel].
    { change (S (pair a (list_code xs)) <= 0) in H; lia. }
  change (head (cons a (list_code xs)) ::
    list_decode_fuel fuel (tail (cons a (list_code xs))) = a :: xs).
  rewrite head_cons, tail_cons; f_equal; apply IH.
  pose proof (cons_fields_lt a (list_code xs)); cbn [list_code] in H; lia.
Qed.
Theorem list_decode_code xs : list_decode (list_code xs) = xs.
Proof. apply list_decode_fuel_exact; reflexivity. Qed.
Theorem list_code_injective xs ys : list_code xs = list_code ys -> xs=ys.
Proof. intro E; apply (f_equal list_decode) in E; now rewrite !list_decode_code in E. Qed.
Theorem list_code_decode n : list_code (list_decode n) = n.
Proof.
  enough (H : forall fuel n, n <= fuel -> list_code (list_decode_fuel fuel n)=n).
  { apply H; reflexivity. }
  clear n; induction fuel; intros [|n] H; try reflexivity; try lia.
  cbn [list_decode_fuel list_code]; rewrite IHfuel.
  - unfold cons, head, tail; rewrite pair_eta; lia.
  - pose proof (tail_lt (S n) ltac:(lia)); lia.
Qed.

Definition universe i := list_code [0;i].
Definition variable i := list_code [1;i].
Definition product A B := list_code [2;A;B].
Definition abstraction A t := list_code [3;A;t].
Definition application f x := list_code [4;f;x].

Fixpoint term_code {n} (t : Term nat n) : nat :=
  match t with
  | 𝓤 i => universe i
  | var i => variable (Q.quote_fin i)
  | Π A B => product (term_code A) (term_code B)
  | lam A t => abstraction (term_code A) (term_code t)
  | app f x => application (term_code f) (term_code x)
  end.
Fixpoint context_code {n} (G : Ctx nat n) : nat :=
  match G with
  | Context.ε => 0
  | Context.cons G A => cons (term_code A) (context_code G)
  end.

Fixpoint term_decode_fuel fuel n k : option (Term nat n) :=
  match fuel with
  | 0 => None
  | S fuel =>
    match list_decode k with
    | [0;i] => Some (𝓤 i)
    | [1;i] => option_map (@var nat n) (Q.decode_fin n i)
    | [2;A;B] =>
      match term_decode_fuel fuel n A,term_decode_fuel fuel (S n) B with
      | Some a,Some b => Some (Π a b) | _,_ => None end
    | [3;A;t] =>
      match term_decode_fuel fuel n A,term_decode_fuel fuel (S n) t with
      | Some a,Some m => Some (lam a m) | _,_ => None end
    | [4;f;x] =>
      match term_decode_fuel fuel n f,term_decode_fuel fuel n x with
      | Some m,Some u => Some (app m u) | _,_ => None end
    | _ => None
    end
  end.
Definition term_decode n k := term_decode_fuel (S k) n k.
Local Opaque list_decode list_code.

Lemma ternary_fields_lt tag a b :
  a < list_code [tag;a;b] /\ b < list_code [tag;a;b].
Proof.
  cbn [list_code]; pose proof (cons_fields_lt tag (cons a (cons b 0)));
  pose proof (cons_fields_lt a (cons b 0)); pose proof (cons_fields_lt b 0); lia.
Qed.
Lemma term_decode_fuel_code n (t : Term nat n) : forall fuel,
  term_code t < fuel -> term_decode_fuel fuel n (term_code t)=Some t.
Proof.
  induction t; intros [|fuel] H; try lia;
    cbn [term_decode_fuel term_code];
    unfold universe, variable, product, abstraction, application;
    rewrite list_decode_code; cbn.
  - reflexivity.
  - rewrite IHt1, IHt2; try reflexivity;
      pose proof (ternary_fields_lt 2 (term_code t1) (term_code t2)); change (list_code [2;term_code t1;term_code t2] < S fuel) in H; lia.
  - now rewrite Q.decode_quote_fin.
  - rewrite IHt1, IHt2; try reflexivity;
      pose proof (ternary_fields_lt 3 (term_code t1) (term_code t2)); change (list_code [3;term_code t1;term_code t2] < S fuel) in H; lia.
  - rewrite IHt1, IHt2; try reflexivity;
      pose proof (ternary_fields_lt 4 (term_code t1) (term_code t2)); change (list_code [4;term_code t1;term_code t2] < S fuel) in H; lia.
Qed.
Theorem term_decode_code n (t : Term nat n) : term_decode n (term_code t)=Some t.
Proof. apply term_decode_fuel_code; lia. Qed.
Theorem term_code_injective n (t u : Term nat n) : term_code t=term_code u -> t=u.
Proof. intro E; apply (f_equal (term_decode n)) in E; rewrite !term_decode_code in E; congruence. Qed.

Theorem term_decode_fuel_sound fuel : forall n k (t : Term nat n),
  term_decode_fuel fuel n k=Some t -> k=term_code t.
Proof.
  induction fuel; intros n k t H; [discriminate |].
  cbn [term_decode_fuel] in H.
  destruct (list_decode k) as [|tag [|a [|b [|c xs]]]] eqn:E;
    try discriminate;
    destruct tag as [|[|[|[|[|tag]]]]]; try discriminate; cbn in H.
  - inversion H; subst; unfold universe; cbn [term_code]; unfold universe.
    rewrite <- E; symmetry; apply list_code_decode.
  - destruct (Q.decode_fin n a) eqn:D; cbn in H; try discriminate.
    inversion H; subst; cbn [term_code]; unfold variable.
    rewrite (Q.decode_fin_sound _ _ _ D), <- E; symmetry; apply list_code_decode.
  - destruct (term_decode_fuel fuel n a) eqn:D1,
      (term_decode_fuel fuel (S n) b) eqn:D2; try discriminate.
    inversion H; subst; cbn [term_code]; unfold product.
    rewrite <- (IHfuel _ _ _ D1), <- (IHfuel _ _ _ D2), <- E;
      symmetry; apply list_code_decode.
  - destruct (term_decode_fuel fuel n a) eqn:D1,
      (term_decode_fuel fuel (S n) b) eqn:D2; try discriminate.
    inversion H; subst; cbn [term_code]; unfold abstraction.
    rewrite <- (IHfuel _ _ _ D1), <- (IHfuel _ _ _ D2), <- E;
      symmetry; apply list_code_decode.
  - destruct (term_decode_fuel fuel n a) eqn:D1,
      (term_decode_fuel fuel n b) eqn:D2; try discriminate.
    inversion H; subst; cbn [term_code]; unfold application.
    rewrite <- (IHfuel _ _ _ D1), <- (IHfuel _ _ _ D2), <- E;
      symmetry; apply list_code_decode.
Qed.
Theorem term_decode_exact n k (t : Term nat n) :
  term_decode n k=Some t <-> k=term_code t.
Proof. split; [apply term_decode_fuel_sound | intro E; subst; apply term_decode_code]. Qed.

(** Exactly the newest-first tail discipline of DerivationTrace.mm1.
    Every natural number is a finite list code; no well-coded-list premise
    is hidden in the numerical trace predicate. *)
Fixpoint trace {J : Type} (rule : J -> list J -> Prop) (xs : list J) : Prop :=
  match xs with [] => True | x::xs => rule x xs /\ trace rule xs end.
Definition derives {J : Type} (rule : J -> list J -> Prop) j :=
  exists xs, trace rule xs /\ In j xs.
Definition numerical_trace (rule : nat -> nat -> Prop) k :=
  trace (fun j xs => rule j (list_code xs)) (list_decode k).
Definition numerical_derives (rule : nat -> nat -> Prop) j :=
  exists k, numerical_trace rule k /\ In j (list_decode k).

Theorem numerical_trace_exact rule xs :
  numerical_trace rule (list_code xs) <->
  trace (fun j ys => rule j (list_code ys)) xs.
Proof. unfold numerical_trace; now rewrite list_decode_code. Qed.
Theorem numerical_derives_exact rule j :
  numerical_derives rule j <-> derives (fun j xs => rule j (list_code xs)) j.
Proof.
  split.
  - intros [k [HT HM]]; exists (list_decode k); auto.
  - intros [xs [HT HM]]; exists (list_code xs); unfold numerical_trace;
      rewrite list_decode_code; auto.
Qed.

Theorem trace_invariant {J} (rule : J -> list J -> Prop) (P : J -> Prop)
  (step : forall j xs, Forall P xs -> rule j xs -> P j) xs :
  trace rule xs -> Forall P xs.
Proof. induction xs; cbn; intro H; constructor; [apply (step _ _ (IHxs (proj2 H))), H | apply IHxs,H]. Qed.
Theorem derives_invariant {J} (rule : J -> list J -> Prop) (P : J -> Prop)
  (step : forall j xs, Forall P xs -> rule j xs -> P j) j :
  derives rule j -> P j.
Proof.
  intros [xs [HT HM]]; pose proof (trace_invariant rule P step xs HT) as H.
  rewrite Forall_forall in H; auto.
Qed.

Theorem trace_append {J} (rule : J -> list J -> Prop)
  (mono : forall j xs ys, incl xs ys -> rule j xs -> rule j ys) xs ys :
  trace rule xs -> trace rule ys -> trace rule (xs++ys).
Proof.
  induction xs; cbn; intros H K; auto; split.
  - apply (mono a xs (xs++ys)); [intros j Hj; apply in_or_app; auto | exact (proj1 H)].
  - apply IHxs; auto; exact (proj2 H).
Qed.

Theorem derives_rule {J} (rule : J -> list J -> Prop)
  (mono : forall j xs ys, incl xs ys -> rule j xs -> rule j ys) j ps :
  rule j ps -> Forall (derives rule) ps -> derives rule j.
Proof.
  intros HR HP.
  assert (HC : exists xs, trace rule xs /\ incl ps xs).
  { clear HR; induction HP as [|p ps [xs [HT HM]] HP [ys [HU HI]]].
    - exists []; split; [exact I | intros x H; inversion H].
    - exists (xs++ys); split; [apply (trace_append rule mono); assumption |].
      intros q [-> | HQ]; apply in_or_app; [left; exact HM | right; apply HI,HQ]. }
  destruct HC as [xs [HT HI]]; exists (j::xs); split;
    [split; [apply (mono j ps xs HI),HR | exact HT] | now left].
Qed.

End MM0ArithmeticSyntax.

Print Assumptions MM0ArithmeticSyntax.pair_literal.
Print Assumptions MM0ArithmeticSyntax.list_decode_code.
Print Assumptions MM0ArithmeticSyntax.list_code_decode.
Print Assumptions MM0ArithmeticSyntax.term_decode_code.
Print Assumptions MM0ArithmeticSyntax.term_code_injective.
