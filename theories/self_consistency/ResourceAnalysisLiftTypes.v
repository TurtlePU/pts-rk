(** Typed constructors of the independent six-rule native graph. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceAnalysisLift NamedAbstraction SortedLambdaCheck.
Import ListNotations.
Module ResourceAnalysisLiftTypes.
Import CommonCodes Core Structural ResourceAnalysisNative.ResourceAnalysisNative ResourceAnalysisLift.ResourceAnalysisLift.
Definition ctor_skeleton trace g0 g1 r := nlams
 ([(0,C)]++lift_args_from trace(NApp g0(NVar 0))(NApp g1(NVar 0))r++lift_fields_from trace)
 (napps(NVar(method r))(map(fun it=>let i:=fst it in
  if recursive r i then use(NVar i)else NVar i)(lift_args(family false)(family true)r))).
Definition type_skeleton trace g0 g1 r := npis
 ([(0,C)]++lift_args_from trace(NApp g0(NVar 0))(NApp g1(NVar 0))r)
 (lift_conclusion(NApp g0(NVar 0))(NApp g1(NVar 0))r).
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
End ResourceAnalysisLiftTypes.
Print Assumptions ResourceAnalysisLiftTypes.open_type_sorted.
