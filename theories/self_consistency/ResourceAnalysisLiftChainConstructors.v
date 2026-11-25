(** Original-PTS constructor typings for the independent lifting chain.
    Reflection sees only an abstract, already typed one-step Lift family.
    Original substitution then installs the actual unchanged native program. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceAnalysisLiftChain SortedLambdaCheck.
Import ListNotations.
Module ResourceAnalysisLiftChainConstructors.
Import CommonCodes Core Structural ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.
Import NamedTemplates.NamedTemplates.
Definition type_skeleton lifting chain is_step :=
 npis([(0,C)]++args_from lifting(NApp chain(NVar 0))is_step)
  (napps(NApp chain(NVar 0))(result is_step)).
Definition ctor_skeleton lifting chain is_step :=
 nlams([(0,C)]++args_from lifting(NApp chain(NVar 0))is_step++fields_from lifting)
  (napps(NVar(if is_step then 22 else 21))
   (map(fun field=>let i:=fst field in if Nat.eqb i 52 then use(NVar i)else NVar i)
    (args_from lifting(NApp chain(NVar 0))is_step))).
Definition type_template lifting is_step := type_skeleton lifting(family_template lifting)is_step.
Definition ctor_template lifting is_step := ctor_skeleton lifting(family_template lifting)is_step.
Definition open_type is_step : Term nat 1 :=
 match assemble(type_template(NVar 90)is_step)[90]with Some t=>t|None=>𝓤 0 end.
Definition open_constructor is_step : Term nat 1 :=
 match assemble(ctor_template(NVar 90)is_step)[90]with Some t=>t|None=>𝓤 0 end.
Lemma open_type_sorted is_step :
 Typed(ε & ResourceAnalysisLift.ResourceAnalysisLift.graph_type)(open_type is_step)(𝓤(constructor_rank is_step)).
Proof. destruct is_step;RkCheck.certify_with 4096. Qed.
Lemma open_constructor_typed is_step :
 Typed(ε & ResourceAnalysisLift.ResourceAnalysisLift.graph_type)(open_constructor is_step)(open_type is_step).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 4096(open_constructor is_step)
  (ε & ResourceAnalysisLift.ResourceAnalysisLift.graph_type)(open_type is_step)(constructor_rank is_step)).
 - exact(wf_cons 4 wf_empty ResourceAnalysisLift.ResourceAnalysisLift.graph_type_sorted).
 - apply open_type_sorted.
 - destruct is_step;vm_compute;reflexivity.
Qed.
Lemma family_inline n(e:environment n) :
 evaluate(family_template(NClosed(ResourceAnalysisLift.ResourceAnalysisLift.graph false)))e=
 evaluate(NClosed family)e.
Proof. apply evaluate_close. Qed.
Lemma plug_closed x c t : plug x(NClosed c)t=substitute_named x c t.
Proof. induction t;cbn[plug substitute_named];try rewrite IHt1;try rewrite IHt2;reflexivity. Qed.
Lemma type_holes (lifting:closed_term) is_step : type_template(NClosed lifting)is_step=
 plug 91(family_template(NClosed lifting))(type_skeleton(NClosed lifting)(NVar 91)is_step).
Proof. destruct is_step;reflexivity. Qed.
Lemma ctor_holes (lifting:closed_term) is_step : ctor_template(NClosed lifting)is_step=
 plug 91(family_template(NClosed lifting))(ctor_skeleton(NClosed lifting)(NVar 91)is_step).
Proof. destruct is_step;reflexivity. Qed.
Lemma type_filled_evaluate is_step :
 evaluate(type_template(NClosed(ResourceAnalysisLift.ResourceAnalysisLift.graph false))is_step)(names [])=
 Some(constructor_type is_step).
Proof.
 rewrite type_holes.
 rewrite(plug_congruence _ 91 _ (NClosed family)family_inline).
 rewrite plug_closed.
 destruct is_step;apply close_evaluate.
Qed.
Lemma ctor_filled_evaluate is_step :
 evaluate(ctor_template(NClosed(ResourceAnalysisLift.ResourceAnalysisLift.graph false))is_step)(names [])=
 Some(constructor is_step).
Proof.
 rewrite ctor_holes.
 rewrite(plug_congruence _ 91 _ (NClosed family)family_inline).
 rewrite plug_closed.
 destruct is_step;apply close_evaluate.
Qed.
Lemma type_substitute c is_step : substitute_named 90 c(type_template(NVar 90)is_step)=
 type_template(NClosed c)is_step.
Proof. destruct is_step;reflexivity. Qed.
Lemma ctor_substitute c is_step : substitute_named 90 c(ctor_template(NVar 90)is_step)=
 ctor_template(NClosed c)is_step.
Proof. destruct is_step;reflexivity. Qed.
Lemma fill_type is_step :
 subst(open_type is_step)(ResourceAnalysisLift.ResourceAnalysisLift.graph false)=constructor_type is_step.
Proof.
 pose proof(evaluate_subst(type_template(NVar 90)is_step)90
  (ResourceAnalysisLift.ResourceAnalysisLift.graph false)(open_type is_step)
  (ltac:(destruct is_step;reflexivity)))as E.
 assert(F:evaluate(type_template(NVar 90)is_step)
  (singleton 90(ResourceAnalysisLift.ResourceAnalysisLift.graph false))=Some(constructor_type is_step)).
 { rewrite(evaluate_ext _ _(singleton 90(ResourceAnalysisLift.ResourceAnalysisLift.graph false))
    (update(names [])90(lift_closed(ResourceAnalysisLift.ResourceAnalysisLift.graph false)))).
   - rewrite <-evaluate_substitute_named,type_substitute;apply type_filled_evaluate.
   - intro x;unfold singleton,update,names;rewrite lift_closed_zero;destruct(Nat.eqb x 90);reflexivity. }
 exact(f_equal(fun t=>match t with Some t=>t|None=>𝓤 0 end)(eq_trans(eq_sym E)F)).
Qed.
Lemma fill_constructor is_step :
 subst(open_constructor is_step)(ResourceAnalysisLift.ResourceAnalysisLift.graph false)=constructor is_step.
Proof.
 pose proof(evaluate_subst(ctor_template(NVar 90)is_step)90
  (ResourceAnalysisLift.ResourceAnalysisLift.graph false)(open_constructor is_step)
  (ltac:(destruct is_step;reflexivity)))as E.
 assert(F:evaluate(ctor_template(NVar 90)is_step)
  (singleton 90(ResourceAnalysisLift.ResourceAnalysisLift.graph false))=Some(constructor is_step)).
 { rewrite(evaluate_ext _ _(singleton 90(ResourceAnalysisLift.ResourceAnalysisLift.graph false))
    (update(names [])90(lift_closed(ResourceAnalysisLift.ResourceAnalysisLift.graph false)))).
   - rewrite <-evaluate_substitute_named,ctor_substitute;apply ctor_filled_evaluate.
   - intro x;unfold singleton,update,names;rewrite lift_closed_zero;destruct(Nat.eqb x 90);reflexivity. }
 exact(f_equal(fun t=>match t with Some t=>t|None=>𝓤 0 end)(eq_trans(eq_sym E)F)).
Qed.
Theorem constructor_type_sorted is_step :
 Typed ε(constructor_type is_step)(𝓤(constructor_rank is_step)).
Proof.
 pose proof(Typing.substitution_lemma RankSorts
  (ResourceAnalysisLift.ResourceAnalysisLift.graph false)ResourceAnalysisLift.ResourceAnalysisLift.graph_type
  (open_type is_step)(𝓤(constructor_rank is_step))(open_type_sorted is_step)
  (ResourceAnalysisLift.ResourceAnalysisLift.graph_sorted false))as H.
 change(Typed ε(subst(open_type is_step)(ResourceAnalysisLift.ResourceAnalysisLift.graph false))
  (𝓤(constructor_rank is_step)))in H.
 now rewrite fill_type in H.
Qed.
Theorem constructor_typed is_step : Typed ε(constructor is_step)(constructor_type is_step).
Proof.
 pose proof(Typing.substitution_lemma RankSorts
  (ResourceAnalysisLift.ResourceAnalysisLift.graph false)ResourceAnalysisLift.ResourceAnalysisLift.graph_type
  (open_constructor is_step)(open_type is_step)(open_constructor_typed is_step)
  (ResourceAnalysisLift.ResourceAnalysisLift.graph_sorted false))as H.
 now rewrite fill_constructor,fill_type in H.
Qed.
Corollary zero_typed : Typed ε zero zero_type.
Proof. exact(constructor_typed false). Qed.
Corollary step_typed : Typed ε step step_type.
Proof. exact(constructor_typed true). Qed.
End ResourceAnalysisLiftChainConstructors.
Print Assumptions ResourceAnalysisLiftChainConstructors.constructor_type_sorted.
Print Assumptions ResourceAnalysisLiftChainConstructors.constructor_typed.
Print Assumptions ResourceAnalysisLiftChainConstructors.zero_typed.
Print Assumptions ResourceAnalysisLiftChainConstructors.step_typed.
