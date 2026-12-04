(** Extensionality and hierarchy hold in the exact finite claim contexts.
    Native lift transport is isolated here and supplied by the axiom wrapper. *)
From Hw Require Import Syntax Theories BinaryCodec SyntaxCodec EARelationalSemantics EARelationalModelLaws
  EANativeFieldSemantics EANativeTowerSemantics EAAckermannBits EAAckermannExtensionality
  EAAckermannVBarSemantics EAAckermannVBarExistence EAAckermannVBarLaw
  EAProofPredicateBinaryHAxioms EAProofNativeFixedSyntax EAProofNativeContextTruth
  EAProofNativeContextValues EAProofNativeEqualitySoundness EAProofNativeBinaryHContexts EAProofNativeBinaryHValues
  EACodedSatisfactionAccess EACodedSatisfactionTerms EACodedSatisfactionTruncationSemantics
  EACodedSatisfactionTruncation.
Unset Implicit Arguments.

Section Soundness.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Variables cap D slots stride values c w n B z length k : er_carrier M.
Hypothesis Hz : er_zero M z.
Hypothesis Hhead : ean_field M c w z D.
Hypothesis Htrace : ent_tower_trace M c w n B.
Hypothesis Htable : ecs_term_table M cap D slots stride c w n B length values.
Hypothesis Hslots : ~er_order M slots cap.
Hypothesis Hkslots : er_successor M k slots.
Hypothesis Hcapacity : ecs_capacity M D k stride.

Theorem eac_extensionality_meaning fields assignment a b :
  eann_fixed_value M (enc_term (Var 0)) (fields 4) -> er_order M (fields 4) cap ->
  ~er_order M D a -> ~er_order M D b ->
  ecs_value M values D stride (fields 0) assignment a -> ecs_value M values D stride (fields 1) assignment b ->
  (forall x, ~er_order M D x -> forall updated, ecs_truncated_push M assignment D stride x updated ->
    ecs_value M values D stride (fields 2) updated a) ->
  (forall x, ~er_order M D x -> forall updated, ecs_truncated_push M assignment D stride x updated ->
    ecs_value M values D stride (fields 3) updated b) ->
  eac_binary_h_meaning M D stride values c w n B fields EAP_Ext assignment.
Proof.
  intros Hfixed Hfixedcap Ha Hb HreadA HreadB Hleft Hright.
  cbn [eac_binary_h_meaning].
  rewrite (eac_known_atomic M classic HM D stride values fields false 0 1 assignment a b Ha Hb HreadA HreadB).
  assert (E : forall x, ~er_order M D x -> forall updated,
    ecs_truncated_push M assignment D stride x updated ->
    ((eac_atomic_value M true D (fun s v => ecs_value M values D stride (fields 4) s v)
        (fun s v => ecs_value M values D stride (fields 2) s v) updated <->
      eac_atomic_value M true D (fun s v => ecs_value M values D stride (fields 4) s v)
        (fun s v => ecs_value M values D stride (fields 3) s v) updated) <->
      (eaa_member M x a <-> eaa_member M x b))).
  { intros x Hx updated Hpush.
    pose proof (eac_fixed_zero_read M classic HM cap D slots stride values c w n B z length k
      Hz Htable Hslots Hcapacity (fields 4) assignment x updated Hfixed Hfixedcap Hx Hpush) as HreadX.
    rewrite (eac_known_atomic M classic HM D stride values fields true 4 2 updated x a
      Hx Ha HreadX (Hleft x Hx updated Hpush)),
      (eac_known_atomic M classic HM D stride values fields true 4 3 updated x b
        Hx Hb HreadX (Hright x Hx updated Hpush)). reflexivity. }
  split.
  - intros Hab x Hx updated Hpush. apply (proj2 (E x Hx updated Hpush)).
    exact (eaa_member_proper M classic HM x x a b (er_eq_refl M A x) Hab).
  - intro H. assert (Heq : forall x, ~er_order M D x -> (eaa_member M x a <-> eaa_member M x b)).
    { intros x Hx. destruct (ecs_truncated_push_total M classic HM assignment D stride x k Hcapacity Hx)
        as [updated [_ Hpush]]. exact (proj1 (E x Hx updated Hpush) (H x Hx updated Hpush)). }
    apply (eaa_extensionality M classic HM a b). intro x. split; intro Hmember.
    + exact (proj1 (Heq x (eav_member_domain M classic HM D a x Ha Hmember)) Hmember).
    + exact (proj2 (Heq x (eav_member_domain M classic HM D b x Hb Hmember)) Hmember).
Qed.

Theorem eac_hierarchy_meaning fields assignment a b v :
  eann_fixed_value M (enc_term (Var 0)) (fields 4) -> er_order M (fields 4) cap ->
  eann_fixed_value M (enc_term (vh (Var 1))) (fields 5) -> er_order M (fields 5) cap ->
  ~er_order M D a -> ~er_order M D b -> ~er_order M D v ->
  ecs_value M values D stride (fields 0) assignment a -> ecs_value M values D stride (fields 1) assignment b ->
  eav_graph M c w n B a v ->
  (forall x, ~er_order M D x -> forall outer, ecs_truncated_push M assignment D stride x outer ->
    ecs_value M values D stride (fields 2) outer a) ->
  (forall x, ~er_order M D x -> forall outer, ecs_truncated_push M assignment D stride x outer ->
    forall y, ~er_order M D y -> forall inner, ecs_truncated_push M outer D stride y inner ->
      ecs_value M values D stride (fields 3) inner b) ->
  eac_binary_h_meaning M D stride values c w n B fields EAP_Hierarchy assignment.
Proof.
  intros H0 H0cap H1 H1cap Ha Hb Hv HreadA HreadB Hgraph Hleft Hright.
  cbn [eac_binary_h_meaning].
  rewrite (eac_known_vh_atomic M classic HM D stride values c w n B (fields 0) (fields 1)
    assignment a b v Ha Hb Hv HreadA HreadB Hgraph).
  assert (Eouter : forall x, ~er_order M D x -> forall outer,
    ecs_truncated_push M assignment D stride x outer ->
    (eac_atomic_value M true D (fun s v => ecs_value M values D stride (fields 4) s v)
      (fun s v => ecs_value M values D stride (fields 2) s v) outer <-> eaa_member M x a)).
  { intros x Hx outer Hpush. apply (eac_known_atomic M classic HM D stride values fields true 4 2 outer x a Hx Ha).
    - exact (eac_fixed_zero_read M classic HM cap D slots stride values c w n B z length k
        Hz Htable Hslots Hcapacity (fields 4) assignment x outer H0 H0cap Hx Hpush).
    - exact (Hleft x Hx outer Hpush). }
  assert (Einner : forall x, ~er_order M D x -> forall outer,
    ecs_truncated_push M assignment D stride x outer -> forall u, ~er_order M D u -> eav_graph M c w n B x u ->
    forall y, ~er_order M D y -> forall inner, ecs_truncated_push M outer D stride y inner ->
    ((eac_atomic_value M true D (fun s v => ecs_value M values D stride (fields 4) s v)
        (fun s v => ecs_value M values D stride (fields 3) s v) inner ->
      eac_atomic_value M true D (fun s v => ecs_value M values D stride (fields 4) s v)
        (fun s v => ecs_value M values D stride (fields 5) s v) inner) <->
      (eaa_member M y b -> eaa_member M y u))).
  { intros x Hx outer Houter u Hu Hxu y Hy inner Hinner.
    pose proof (eac_fixed_zero_read M classic HM cap D slots stride values c w n B z length k
      Hz Htable Hslots Hcapacity (fields 4) outer y inner H0 H0cap Hy Hinner) as HreadY.
    pose proof (eac_fixed_vh_one_read M classic HM cap D slots stride values c w n B z length k
      Hz Hhead Htrace Htable Hslots Hkslots Hcapacity (fields 5) assignment x outer y inner u
      H1 H1cap Hx Houter Hy Hinner Hxu) as HreadU.
    rewrite (eac_known_atomic M classic HM D stride values fields true 4 3 inner y b Hy Hb HreadY
      (Hright x Hx outer Houter y Hy inner Hinner)),
      (eac_known_atomic M classic HM D stride values fields true 4 5 inner y u Hy Hu HreadY HreadU). reflexivity. }
  rewrite (eav_recursive_bounded M classic HM c w n B z D a v Hz Hhead Htrace Ha Hgraph b).
  split.
  - intros [x [u [Hx [Hu [Hxa [Hxu Hsub]]]]]].
    destruct (ecs_truncated_push_total M classic HM assignment D stride x k Hcapacity Hx) as [outer [_ Hpush]].
    exists x,outer. split; [exact Hx|]. split; [exact Hpush|]. split.
    + exact (proj2 (Eouter x Hx outer Hpush) Hxa).
    + intros y Hy inner Hinner. exact (proj2 (Einner x Hx outer Hpush u Hu Hxu y Hy inner Hinner) (Hsub y)).
  - intros [x [outer [Hx [Hpush [Hxa Hsub]]]]].
    destruct (eav_graph_total M classic HM c w n B z D x Hz Hhead Htrace Hx) as [u [Hu Hxu]].
    exists x,u. split; [exact Hx|]. split; [exact Hu|]. split.
    + exact (proj1 (Eouter x Hx outer Hpush) Hxa).
    + split; [exact Hxu|]. intros y Hy.
      pose proof (eav_member_domain M classic HM D b y Hb Hy) as HyD.
      destruct (ecs_truncated_push_total M classic HM outer D stride y k Hcapacity HyD) as [inner [_ Hinner]].
      exact (proj1 (Einner x Hx outer Hpush u Hu Hxu y HyD inner Hinner) (Hsub y HyD inner Hinner) Hy).
Qed.

End Soundness.
Print Assumptions eac_extensionality_meaning.
Print Assumptions eac_hierarchy_meaning.
