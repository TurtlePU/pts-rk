(** Actual original-PTS constructors of the joint traversal graph.  The
    operation families are checked abstractly and then filled by ORIGINAL
    simultaneous substitution with their independently proved programs. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
 DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceSubstitutionWalk SortedLambdaCheck.
Import ListNotations.
Module ResourceSubstitutionWalkConstructorCore.
Import CommonCodes Core Structural ResourceSubstitutionWalk.ResourceSubstitutionWalk.
Definition local g := napps g[NVar 0;NVar 1].
Definition type_skeleton chain analysis trace substitution lifting g0 g1 r :=
 npis(globals++args_from chain analysis trace substitution lifting(local g0)(local g1)r)
 (conclusion(local g0)(local g1)r).
Definition ctor_skeleton chain analysis trace substitution lifting g0 g1 r :=
 nlams(globals++args_from chain analysis trace substitution lifting(local g0)(local g1)r++
 fields_from chain analysis trace substitution lifting)
 (napps(NVar(method r))(map(fun field=>let i:=fst field in
 if recursive r i then use(NVar i)else NVar i)
 (args_from chain analysis trace substitution lifting(local g0)(local g1)r))).
Definition type_template chain analysis trace substitution lifting r :=
 type_skeleton chain analysis trace substitution lifting
 (graph_template false chain analysis trace substitution lifting)
 (graph_template true chain analysis trace substitution lifting)r.
Definition ctor_template chain analysis trace substitution lifting r :=
 ctor_skeleton chain analysis trace substitution lifting
 (graph_template false chain analysis trace substitution lifting)
 (graph_template true chain analysis trace substitution lifting)r.
Definition open_type r : Term nat 5 := match assemble
 (type_template(NVar 90)(NVar 91)(NVar 92)(NVar 93)(NVar 94)r)open_names
 with Some t=>t|None=>𝓤 0 end.
Definition open_constructor r : Term nat 5 := match assemble
 (ctor_template(NVar 90)(NVar 91)(NVar 92)(NVar 93)(NVar 94)r)open_names
 with Some t=>t|None=>𝓤 0 end.
Lemma lifting_type_sorted : Typed ε lifting_type(𝓤 4).
Proof. RkCheck.certify_with 1024. Qed.
Lemma open_context_wf : wf (sig:=RankSorts) open_context.
Proof.
 apply(wf_cons 4).
 - apply(wf_cons 4).
   + apply(wf_cons 5).
     * apply(wf_cons 4).
       -- apply(wf_cons 4 wf_empty LC.family_type_sorted).
       -- exact(lift_closed_typed _ _ _ N.graph_type_sorted).
     * exact(lift_closed_typed _ _ _ CMP.trace_type_sorted).
   + exact(lift_closed_typed _ _ _ SS.substitution_type_sorted).
 - exact(lift_closed_typed _ _ _ lifting_type_sorted).
Qed.
Lemma open_type_sorted r : Typed open_context(open_type r)(𝓤(constructor_rank r)).
Proof. destruct r;RkCheck.certify_with 8192. Qed.
Lemma open_constructor_typed r : Typed open_context(open_constructor r)(open_type r).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 8192
 (open_constructor r)open_context(open_type r)(constructor_rank r)).
 - exact open_context_wf.
 - exact(open_type_sorted r).
 - destruct r;vm_compute;reflexivity.
Qed.
Lemma plug_closed x c t : NT.plug x(NClosed c)t=NT.substitute_named x c t.
Proof. induction t;cbn[NT.plug NT.substitute_named];try rewrite IHt1;try rewrite IHt2;reflexivity. Qed.
Lemma type_holes chain analysis trace substitution lifting r :
 type_template(NClosed chain)(NClosed analysis)(NClosed trace)(NClosed substitution)(NClosed lifting)r=
 NT.plug 95(graph_template false(NClosed chain)(NClosed analysis)(NClosed trace)(NClosed substitution)(NClosed lifting))
 (NT.plug 96(graph_template true(NClosed chain)(NClosed analysis)(NClosed trace)(NClosed substitution)(NClosed lifting))
 (type_skeleton(NClosed chain)(NClosed analysis)(NClosed trace)(NClosed substitution)(NClosed lifting)(NVar 95)(NVar 96)r)).
Proof. destruct r;reflexivity. Qed.
Lemma ctor_holes chain analysis trace substitution lifting r :
 ctor_template(NClosed chain)(NClosed analysis)(NClosed trace)(NClosed substitution)(NClosed lifting)r=
 NT.plug 95(graph_template false(NClosed chain)(NClosed analysis)(NClosed trace)(NClosed substitution)(NClosed lifting))
 (NT.plug 96(graph_template true(NClosed chain)(NClosed analysis)(NClosed trace)(NClosed substitution)(NClosed lifting))
 (ctor_skeleton(NClosed chain)(NClosed analysis)(NClosed trace)(NClosed substitution)(NClosed lifting)(NVar 95)(NVar 96)r)).
Proof. destruct r;reflexivity. Qed.
End ResourceSubstitutionWalkConstructorCore.
Print Assumptions ResourceSubstitutionWalkConstructorCore.open_type_sorted.
Print Assumptions ResourceSubstitutionWalkConstructorCore.open_constructor_typed.
