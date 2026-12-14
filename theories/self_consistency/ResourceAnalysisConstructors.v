(** Typed constructors of the independent six-rule native graph. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceAnalysisNative NamedAbstraction SortedLambdaCheck ResourceAnalysisConstructorTypes.
Import ListNotations.
Module ResourceAnalysisConstructors.
Import CommonCodes Core Structural ResourceAnalysisNative.ResourceAnalysisNative.
Definition constructor_type_sorted := ResourceAnalysisConstructorTypes.ResourceAnalysisConstructorTypes.constructor_type_sorted.
Module NT := NamedTemplates.NamedTemplates.
Definition ctor_skeleton trace g0 g1 r := nlams
 ([(0,C)]++args_from trace(NApp g0(NVar 0))(NApp g1(NVar 0))r++fields_from trace)
 (napps(NVar(method r))(map(fun it=>let i:=fst it in
  if recursive r i then use(NVar i)else NVar i)(args(family false)(family true)r))).
Definition type_skeleton trace g0 g1 r := npis
 ([(0,C)]++args_from trace(NApp g0(NVar 0))(NApp g1(NVar 0))r)
 (conclusion(NApp g0(NVar 0))(NApp g1(NVar 0))r).
Definition ctor_template trace r := ctor_skeleton trace(graph_template false trace)(graph_template true trace)r.
Definition type_template trace r := type_skeleton trace(graph_template false trace)(graph_template true trace)r.
Definition open_constructor r : Term nat 1 :=
 match assemble(ctor_template(NVar 90)r)[90]with Some t=>t|None=>𝓤 0 end.
Definition open_type r : Term nat 1 :=
 match assemble(type_template(NVar 90)r)[90]with Some t=>t|None=>𝓤 0 end.
Lemma open_type_sorted r : Typed(ε & CMP.trace_type)(open_type r)(𝓤(constructor_rank r)).
Proof.
 destruct r;eapply RkCheck.check_sound with(fuel:=2048);
 try exact(wf_cons 5 wf_empty CMP.trace_type_sorted);
 time vm_compute;reflexivity.
Qed.
Lemma open_constructor_typed r : Typed(ε & CMP.trace_type)(open_constructor r)(open_type r).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 2048(open_constructor r)
  (ε & CMP.trace_type)(open_type r)(constructor_rank r));
 [exact(wf_cons 5 wf_empty CMP.trace_type_sorted)|apply open_type_sorted|].
 destruct r;time vm_compute;reflexivity.
Qed.
Lemma graph_inline arguments n(e:NT.environment n) :
 NT.evaluate(graph_template arguments(NClosed CMP.trace))e=NT.evaluate(NClosed(graph arguments))e.
Proof. destruct arguments;apply NT.evaluate_close. Qed.
Lemma plug_closed x c t : NT.plug x(NClosed c)t=NT.substitute_named x c t.
Proof. induction t;cbn[NT.plug NT.substitute_named];try rewrite IHt1;try rewrite IHt2;reflexivity. Qed.
Lemma ctor_holes (tr:closed_term) r : ctor_template(NClosed tr)r =
 NT.plug 91(graph_template false(NClosed tr))
  (NT.plug 92(graph_template true(NClosed tr))
   (ctor_skeleton(NClosed tr)(NVar 91)(NVar 92)r)).
Proof. destruct r;reflexivity. Qed.
Lemma skeleton_ctors_exact r :
 NT.evaluate(ctor_template(NClosed CMP.trace)r)(NT.names [])=Some(constructor r).
Proof.
 rewrite ctor_holes.
 rewrite(NT.plug_congruence _ 91 _ (NClosed(graph false))(graph_inline false)).
 rewrite plug_closed,NT.evaluate_substitute_named.
 rewrite(NT.plug_congruence _ 92 _ (NClosed(graph true))(graph_inline true)).
 rewrite plug_closed,<-NT.evaluate_substitute_named.
 destruct r;apply NT.close_evaluate.
Qed.
Lemma type_holes (tr:closed_term) r : type_template(NClosed tr)r =
 NT.plug 91(graph_template false(NClosed tr))
  (NT.plug 92(graph_template true(NClosed tr))
   (type_skeleton(NClosed tr)(NVar 91)(NVar 92)r)).
Proof. destruct r;reflexivity. Qed.
Lemma skeleton_types_exact r :
 NT.evaluate(type_template(NClosed CMP.trace)r)(NT.names [])=Some(constructor_type r).
Proof.
 rewrite type_holes.
 rewrite(NT.plug_congruence _ 91 _ (NClosed(graph false))(graph_inline false)).
 rewrite plug_closed,NT.evaluate_substitute_named.
 rewrite(NT.plug_congruence _ 92 _ (NClosed(graph true))(graph_inline true)).
 rewrite plug_closed,<-NT.evaluate_substitute_named.
 destruct r;apply NT.close_evaluate.
Qed.
Lemma ctor_substitute tr r : NT.substitute_named 90 tr(ctor_template(NVar 90)r)=ctor_template(NClosed tr)r.
Proof. destruct r;reflexivity. Qed.
Lemma type_substitute tr r : NT.substitute_named 90 tr(type_template(NVar 90)r)=type_template(NClosed tr)r.
Proof. destruct r;reflexivity. Qed.
Lemma fill_constructor r : subst(open_constructor r)CMP.trace=constructor r.
Proof.
 assert(E:NT.evaluate(ctor_template(NVar 90)r)(NT.singleton 90 CMP.trace)=Some(subst(open_constructor r)CMP.trace)).
 { apply NT.evaluate_subst;destruct r;reflexivity. }
 assert(F:NT.evaluate(ctor_template(NVar 90)r)(NT.singleton 90 CMP.trace)=Some(constructor r)).
 { rewrite(NT.evaluate_ext _ _(NT.singleton 90 CMP.trace)(NT.update(NT.names [])90(lift_closed CMP.trace))).
   - rewrite <-NT.evaluate_substitute_named,ctor_substitute;apply skeleton_ctors_exact.
   - intro x;unfold NT.singleton,NT.update,NT.names;rewrite lift_closed_zero;destruct(Nat.eqb x 90);reflexivity. }
 exact(f_equal(fun t=>match t with Some t=>t|None=>𝓤 0 end)(eq_trans(eq_sym E)F)).
Qed.
Lemma fill_type r : subst(open_type r)CMP.trace=constructor_type r.
Proof.
 assert(E:NT.evaluate(type_template(NVar 90)r)(NT.singleton 90 CMP.trace)=Some(subst(open_type r)CMP.trace)).
 { apply NT.evaluate_subst;destruct r;reflexivity. }
 assert(F:NT.evaluate(type_template(NVar 90)r)(NT.singleton 90 CMP.trace)=Some(constructor_type r)).
 { rewrite(NT.evaluate_ext _ _(NT.singleton 90 CMP.trace)(NT.update(NT.names [])90(lift_closed CMP.trace))).
   - rewrite <-NT.evaluate_substitute_named,type_substitute;apply skeleton_types_exact.
   - intro x;unfold NT.singleton,NT.update,NT.names;rewrite lift_closed_zero;destruct(Nat.eqb x 90);reflexivity. }
 exact(f_equal(fun t=>match t with Some t=>t|None=>𝓤 0 end)(eq_trans(eq_sym E)F)).
Qed.
Theorem constructor_typed r : Typed ε(constructor r)(constructor_type r).
Proof.
 pose proof(Typing.substitution_lemma RankSorts CMP.trace CMP.trace_type
  (open_constructor r)(open_type r)(open_constructor_typed r)CMP.trace_sorted)as H.
 rewrite fill_constructor,fill_type in H;exact H.
Qed.
End ResourceAnalysisConstructors.
Print Assumptions ResourceAnalysisConstructors.constructor_type_sorted.
Print Assumptions ResourceAnalysisConstructors.constructor_typed.
