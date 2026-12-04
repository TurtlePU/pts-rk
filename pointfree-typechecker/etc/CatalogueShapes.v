From Stdlib Require Import Lists.List.
From PTSrk.Combinatory Require Import ProductCatalogue IdentityCatalogue
  ConstantCatalogue SubstitutionCatalogue CatalogueHilbert CatalogueFreshening.
Import ListNotations CatalogueHilbert.

(** A shape forgets the values of the universe parameters. *)
Definition shape := CatalogueFreshening.label (fun _ => 0).

Definition same_label (x y : Label) : {x = y} + {x <> y}.
Proof. repeat decide equality. Defined.

Definition seeds :=
  [Product (ProductCatalogue.P1 0 0); Identity (IdentityCatalogue.I1 0);
   Constant (ConstantCatalogue.K1 0 0);
   Substitution (SubstitutionCatalogue.make SubstitutionCatalogue.S1 0 0 0 0)].

Definition successors l :=
  (match type_code l with SchemeCode k => [shape k] | SortCode _ => [] end) ++
  (match exposure l with Some k => [shape k] | None => [] end).

Lemma successors_ignore_ranks l : successors (shape l) = successors l.
Proof.
  destruct l as [s|s|s|[s a b c d]]; destruct s; reflexivity.
Qed.

Fixpoint generate (rounds : nat) : list Label :=
  match rounds with
  | 0 => seeds
  | S n => let rows := generate n in
           nodup same_label (rows ++ flat_map successors rows)
  end.

Example number_of_shapes : length (generate 14) = 66.
Proof. vm_compute. reflexivity. Qed.

Lemma membership_test x (rows : list Label) :
  (if in_dec same_label x rows then true else false) = true -> In x rows.
Proof.
  destruct (in_dec same_label x rows); [auto | discriminate].
Qed.

Theorem every_shape_is_generated l : In (shape l) (generate 14).
Proof.
  apply membership_test.
  let rows := eval vm_compute in (generate 14) in
    change ((if in_dec same_label (shape l) rows then true else false) = true).
  destruct l as [s|s|s|[s a b c d]]; destruct s; reflexivity.
Qed.
