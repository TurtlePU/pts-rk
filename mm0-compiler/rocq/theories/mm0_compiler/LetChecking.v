From PTSrk Require Import Syntax Context Typing Ranks.
From PTSrk.MM0Compiler Require Import DependencyScope.

(** Each leading annotated application introduces a new hypothesis while
    checking its body. The requested type is lifted over that hypothesis. *)
Inductive Checked : forall {n}, Ctx nat n -> Term nat n -> Term nat n -> Prop :=
| leaf {n} (G : Ctx nat n) (t K : Term nat n) :
    typ G t K -> Checked G t K
| step {n} (G : Ctx nat n) (A value K : Term nat n) (body : Term nat (S n)) s :
    typ G A (𝓤 s) ->
    typ G value A ->
    Checked (G & A) body (shift K) ->
    Checked G (app (lam A body) value) K.

Theorem recompose {n} (G : Ctx nat n) (t K : Term nat n) :
  Checked G t K -> typ G t K.
Proof.
  intro H. induction H as [n G t K typed | n G A value K body s formed arg _ IH].
  - exact typed.
  - assert (Happ : typ G (app (lam A body) value) (subst (shift K) value)).
    { eapply typ_app.
      - eapply typ_λ; eassumption.
      - exact arg. }
    change (typ G (app (lam A body) value)
      (@subst_at nat 0 n (rename (@wr 0 n) K) value)) in Happ.
    now rewrite erase_excluded in Happ.
Qed.

Print Assumptions recompose.
