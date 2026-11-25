(** Independent finite iteration of ZERO-cutoff AnalysisLift. The selected
    sort is fixed; all eight indices are literal and the proof, classifier and
    residual are shared. Neither endpoint Analysis, Gen nor Valid is a field.
    Motive U13 admits the separate Analysis(base) -> Analysis(final) consumer. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceAnalysisLift NamedInstantiation.
Import ListNotations.
Module ResourceAnalysisLiftChain.
Import CommonCodes Core Structural.
Definition C := BranchingCarrier.BranchingCarrier.C.
Definition E := ResourceExpressionValidity.ResourceExpressionValidity.E.
Definition Zero := ResourceSourceLiftBinary.ResourceSourceLiftBinary.Zero.
Definition indices := [(1,C);(2,C);(3,C);(4,C);(5,C);(6,C);(7,C);(8,E)].
Definition predicate := npis indices(NSort 13).
Definition At p k u v q d e a r := napps p[k;u;v;q;d;e;a;r].
Definition zero_args := [(40,C);(41,C);(42,C);(43,C);(44,E)].
Definition zero_result := [Zero;NVar 40;NVar 40;NVar 41;NVar 42;NVar 42;NVar 43;NVar 44].
Definition step_codes := [(40,C);(41,C);(42,C);(43,C);(44,C);(45,C);
 (46,C);(47,C);(48,C);(49,C);(50,E)].
Definition step_args_from lifting p := step_codes++
 [(51,ResourceSourceLiftBinary.ResourceSourceLiftBinary.Succ(NVar 40)(NVar 41));
  (52,At p(NVar 40)(NVar 42)(NVar 43)(NVar 45)(NVar 46)(NVar 47)(NVar 49)(NVar 50));
  (53,napps lifting[NVar 0;Zero;NVar 43;NVar 44;NVar 45;NVar 47;NVar 48;NVar 49;NVar 50])].
Definition step_result := [NVar 41;NVar 42;NVar 44;NVar 45;NVar 46;NVar 48;NVar 49;NVar 50].
Definition fields_from lifting := [(20,predicate);
 (21,npis zero_args(napps(NVar 20)zero_result));
 (22,npis(step_args_from lifting(NVar 20))(napps(NVar 20)step_result))].
Definition fields := fields_from(NClosed(ResourceAnalysisLift.ResourceAnalysisLift.graph false)).
Definition family_type := close(npis([(0,C)]++indices)(NSort 16))eq_refl.
Definition family_template lifting := nlams([(0,C)]++indices)
 (npis(fields_from lifting)(napps(NVar 20)(map NVar[1;2;3;4;5;6;7;8]))).
Definition family := close(family_template(NClosed(ResourceAnalysisLift.ResourceAnalysisLift.graph false)))eq_refl.
Definition Chain s k u v q d e a r := napps(NClosed family)[s;k;u;v;q;d;e;a;r].
Definition local_family := NApp(NClosed family)(NVar 0).
Definition args_from lifting p (is_step:bool) :=
 if is_step then step_args_from lifting p else zero_args.
Definition result (is_step:bool) := if is_step then step_result else zero_result.
Definition args := args_from(NClosed(ResourceAnalysisLift.ResourceAnalysisLift.graph false))local_family.
Definition constructor_type is_step := close(npis([(0,C)]++args is_step)
 (napps local_family(result is_step)))(ltac:(destruct is_step;reflexivity)).
Definition use h := napps h(map NVar[20;21;22]).
Definition constructor is_step := close(nlams([(0,C)]++args is_step++fields)
 (napps(NVar(if is_step then 22 else 21))
  (map(fun field=>let i:=fst field in if Nat.eqb i 52 then use(NVar i)else NVar i)(args is_step))))
 (ltac:(destruct is_step;reflexivity)).
Definition zero := constructor false.
Definition zero_type := constructor_type false.
Definition step := constructor true.
Definition step_type := constructor_type true.
Definition constructor_rank (is_step:bool) := if is_step then 17 else 16.
Theorem family_type_sorted : Typed ε family_type(𝓤 4).
Proof. RkCheck.certify_with 512. Qed.
Definition open_family : Term nat 1 :=
 match assemble(family_template(NVar 90))[90]with Some t=>t|None=>𝓤 0 end.
Lemma open_family_typed :
 Typed(ε & ResourceAnalysisLift.ResourceAnalysisLift.graph_type)open_family(lift_closed family_type).
Proof. RkCheck.certify_with 2048. Qed.
Theorem family_sorted : Typed ε family family_type.
Proof.
 apply(NamedInstantiation.NamedInstantiation.instantiate_closed
  (family_template(NVar 90))90(ResourceAnalysisLift.ResourceAnalysisLift.graph false)
  ResourceAnalysisLift.ResourceAnalysisLift.graph_type open_family family_type family).
 - reflexivity.
 - apply NamedTemplates.NamedTemplates.close_evaluate.
 - exact(ResourceAnalysisLift.ResourceAnalysisLift.graph_sorted false).
 - exact open_family_typed.
Qed.
End ResourceAnalysisLiftChain.
Print Assumptions ResourceAnalysisLiftChain.family_type_sorted.
Print Assumptions ResourceAnalysisLiftChain.family_sorted.
