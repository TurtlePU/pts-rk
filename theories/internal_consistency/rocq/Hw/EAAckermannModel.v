(** An actual H model inside an arbitrary original EA model.  The only tower
    premises are its native coded trace and its initial field.  Full H
    separation follows from the explicit bounded translation, whose actual
    delta0b guard is proved for every H formula. *)
From Hw Require Import Syntax Theories EARelationalSemantics
  EARelationalModelLaws EANativeFieldSemantics EANativeTowerSemantics
  EAAckermannModelCarrier EAAckermannModelLaws
  EAAckermannInterpretationTemplates HRelationalSemantics.
Unset Implicit Arguments.

Section AckermannModel.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M) (c w n B D : er_carrier M) (z : eah_carrier M D).
Let H := eah_structure M c w n B D z.

Theorem eah_model_separation p rho a : formula_wf TH p = true ->
  exists b, forall x, er_order H x b <->
    er_order H x a /\ er_formula_denote H (er_extend H x rho) p.
Proof.
  intro Hp. destruct (eah_delta0_separation M classic HM c w n B D z
    (eai_separation_template p) (eai_valuation M c w n B D rho) a
    (eai_separation_template_delta0 p)) as [b Hb].
  exists b. intro x. unfold H. rewrite (Hb x),
    (eai_separation_template_denote M classic HM c w n B D z p rho x Hp).
  reflexivity.
Qed.

Theorem eah_tower_model : er_zero M (eah_value M D z) ->
  ean_field M c w (eah_value M D z) D -> ent_tower_trace M c w n B -> hr_model H.
Proof.
  intros Hz Hhead Htrace. constructor.
  - exact (eah_tower_algebra M classic HM c w n B D z Hz Hhead Htrace).
  - exact (eah_model_extensionality M classic HM c w n B D z).
  - exact eah_model_separation.
  - exact (eah_model_hierarchy M classic HM c w n B D z Hz Hhead Htrace).
Qed.

End AckermannModel.

Print Assumptions eah_model_separation.
Print Assumptions eah_tower_model.
