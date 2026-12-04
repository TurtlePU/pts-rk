(** The guarded part of membership and the equality of representatives.
    Fields that the two source sentences do not inspect are parameters. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From UniformTarget Require Cut.
From UniformLogic Require Branch.
From UniformTest Require Order.
From UniformEmpty Require Carrier.
Import FirstOrder FunctionalSyntax.
Module H := Hw.Syntax.

Record rows := Rows {
  function_value : forall n, (nat -> term n) -> H.term -> term n;
  membership_rest : forall n, term n -> term n -> formula n;
  other_atom : forall n, (nat -> term n) -> H.formula -> formula n
}.
Definition value r {n} (env : nat -> term n) t :=
  match t with H.Var i => env i | _ => function_value r n env t end.
Definition membership r {n} (x y : term n) :=
  conjunction (Order.member x y) (membership_rest r n x y).

Fixpoint translate r {n} (c : Carrier.carrier n) (env : nat -> term n) (p : H.formula) : formula n :=
  match p with
  | H.Eq u v => equal (value r env u) (value r env v)
  | H.Rel2 0 u v => membership r (value r env u) (value r env v)
  | H.Imp a b => implication (translate r c env a) (translate r c env b)
  | H.Not a => neg (translate r c env a)
  | H.All b => universal (implication (Carrier.domain (Carrier.lift c) (variable fzero))
                              (translate r (Carrier.lift c) (Branch.bind env) b))
  | a => other_atom r n env a
  end.

Definition guarded_order := Rows (fun _ _ _ => zero)
  (fun _ x _ => equal x x) (fun _ _ _ => falsity).
Lemma empty_row r {n} G (x : term n) : derives G (neg (membership r x zero)).
Proof.
 apply implication_intro. eapply implication_elim; [apply (Order.first_empty _ false x), equality_refl|
 eapply conjunction_left; apply Branch.here].
Qed.

Lemma domain_instance {n} (c : Carrier.carrier n) (x : term n) :
 instantiate (Carrier.domain (Carrier.lift c) (variable fzero)) x = Carrier.domain c x.
Proof.
 destruct c as [b|]; unfold instantiate; cbn [Carrier.domain Carrier.lift].
 - unfold Order.member,neg; cbn [fsubst tsubst fin_match]. now rewrite Robinson.FiniteFold.instance_shift_term.
 - rewrite Cut.good_sub; reflexivity.
Qed.
Print Assumptions empty_row.
