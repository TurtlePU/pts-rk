From PTSrk.PTS Require Import Typing.

Instance RankSorts : Sort_sig nat :=
  { axiom := fun x y => y = 0
  ; rule := fun x y z => z = max (S x) y
  }.

#[refine]
Instance RankSorts_fun :
  Sort_functional_sig nat := {}.
Proof. all: simpl; intros; subst; reflexivity. Qed.

#[refine]
Instance RankSorts_total : Sort_total_sig nat := {}.
Proof. all: intros; eexists; reflexivity. Qed.
