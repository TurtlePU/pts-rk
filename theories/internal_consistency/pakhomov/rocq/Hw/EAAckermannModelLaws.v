(** Set laws of the actual bounded Ackermann structure.  Quantification over
    the subtype loses no members because membership preserves the bound. *)
From Hw Require Import Syntax Theories EARelationalSemantics
  EARelationalModelLaws EANativeOrder EANativeFieldSemantics
  EANativeTowerSemantics EAAckermannBits EAAckermannBounds
  EAAckermannExtensionality EAAckermannComprehension
  EAAckermannVBarSemantics EAAckermannVBarLaw
  EAAckermannModelCarrier HRelationalSemantics.
Unset Implicit Arguments.

Section BoundedModelLaws.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M) (c w n B D : er_carrier M) (z : eah_carrier M D).
Let A := er_model_algebra M HM.
Let H := eah_structure M c w n B D z.

Theorem eah_model_extensionality a b :
  (forall x, er_order H x a <-> er_order H x b) -> er_equality H a b.
Proof.
  intro E. change (er_equality M (eah_value M D a) (eah_value M D b)).
  apply (eaa_extensionality M classic HM). intro i. split; intro Hi.
  - pose proof (eav_member_domain M classic HM D (eah_value M D a) i
      (eah_value_bound M D a) Hi) as Hid.
    exact (proj1 (E (exist _ i Hid)) Hi).
  - pose proof (eav_member_domain M classic HM D (eah_value M D b) i
      (eah_value_bound M D b) Hi) as Hid.
    exact (proj2 (E (exist _ i Hid)) Hi).
Qed.

Theorem eah_subset_iff a b :
  hr_subset H a b <-> eaa_subset M (eah_value M D a) (eah_value M D b).
Proof.
  split.
  - intros Hsub i Hi. pose proof (eav_member_domain M classic HM D (eah_value M D a) i
      (eah_value_bound M D a) Hi) as Hid.
    exact (Hsub (exist _ i Hid) Hi).
  - intros Hsub i Hi. exact (Hsub (eah_value M D i) Hi).
Qed.

Theorem eah_model_hierarchy : er_zero M (eah_value M D z) ->
  ean_field M c w (eah_value M D z) D -> ent_tower_trace M c w n B ->
  forall a b v, er_successor H a v ->
    (er_order H b v <-> exists x u,
      er_order H x a /\ er_successor H x u /\ hr_subset H b u).
Proof.
  intros Hz Hhead Htrace a b v Hv.
  change (eaa_member M (eah_value M D b) (eah_value M D v) <->
    exists x u, er_order H x a /\ er_successor H x u /\ hr_subset H b u).
  rewrite (eav_recursive_bounded M classic HM c w n B (eah_value M D z) D
    (eah_value M D a) (eah_value M D v) Hz Hhead Htrace
    (eah_value_bound M D a) Hv (eah_value M D b)).
  split.
  - intros [x [u [Hx [Hu [Hxa [Hxu Hsub]]]]]].
    exists (exist _ x Hx), (exist _ u Hu). split; [exact Hxa|].
    split; [exact Hxu|]. apply (proj2 (eah_subset_iff b (exist _ u Hu))), Hsub.
  - intros [x [u [Hxa [Hxu Hsub]]]].
    exists (eah_value M D x), (eah_value M D u).
    split; [exact (eah_value_bound M D x)|].
    split; [exact (eah_value_bound M D u)|]. split; [exact Hxa|].
    split; [exact Hxu|]. exact (proj1 (eah_subset_iff b u) Hsub).
Qed.

Theorem eah_delta0_separation p rho a : delta0b TEA p = true ->
  exists b, forall x, er_order H x b <-> er_order H x a /\
    er_formula_denote M (er_extend M (eah_value M D x) rho) p.
Proof.
  intro Hp. destruct (eaa_subset_comprehension M classic HM p rho
    (eah_value M D a) Hp) as [b [Hba Hb]].
  assert (Hbd : ~ er_order M D b).
  { intro HDb. exact (eah_value_bound M D a
      (ean_order_transitive M classic HM D b (eah_value M D a) HDb Hba)). }
  exists (exist _ b Hbd). intro x. exact (Hb (eah_value M D x)).
Qed.

End BoundedModelLaws.

Print Assumptions eah_model_extensionality.
Print Assumptions eah_subset_iff.
Print Assumptions eah_model_hierarchy.
Print Assumptions eah_delta0_separation.
