(** Joint native power-of-two and tower histories over the existing binary
    codes. Clauses use the independent literal successor graph. No source
    acceptance, tower totality or endpoint-validity premise is added. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier
 ResourceSourceLiftBinary SortedLambdaCheck.
Import ListNotations.
Module PositiveNormalizationNativeTower.
Import CommonCodes Core ResourceSourceLiftBinary.ResourceSourceLiftBinary.

Inductive kind := power | tower.
Definition predicate := nArrow C(nArrow C(NSort 8)).
Definition pname k := match k with power=>800|tower=>801 end.
Definition choose (pp pt:named) k := match k with power=>pp|tower=>pt end.
Inductive rule := power_zero | power_step | tower_zero | tower_step.
Definition rules := [power_zero;power_step;tower_zero;tower_step].
Definition method r := match r with power_zero=>810|power_step=>811|tower_zero=>812|tower_step=>813 end.
Definition result_kind r := match r with power_zero|power_step=>power|_=>tower end.
Definition args pp pt r := match r with
 |power_zero|tower_zero=>[]
 |power_step=>[(10,C);(11,C);(12,C);(30,Succ(NVar 10)(NVar 12));
    (40,napps pp[NVar 10;NVar 11])]
 |tower_step=>[(10,C);(11,C);(12,C);(13,C);(30,Succ(NVar 10)(NVar 12));
    (40,napps pt[NVar 10;NVar 11]);(41,napps pp[NVar 11;NVar 13])]
 end.
Definition indices r := match r with
 |power_zero=>[Zero;One]
 |power_step=>[NVar 12;Bit true(NVar 11)]
 |tower_zero=>[Zero;Bit true One]
 |tower_step=>[NVar 12;NVar 13]
 end.
Definition conclusion pp pt r :=napps(choose pp pt(result_kind r))(indices r).
Definition fields :=[(800,predicate);(801,predicate)]++
 map(fun r=>(method r,npis(args(NVar 800)(NVar 801)r)
   (conclusion(NVar 800)(NVar 801)r)))rules.
Definition graph k :=close(nlams[(0,C);(1,C)]
 (npis fields(napps(NVar(pname k))[NVar 0;NVar 1])))
 (ltac:(destruct k;reflexivity)).
Definition graph_type :=close(nArrow C(nArrow C(NSort 10)))eq_refl.
Definition Pow x y:=napps(NClosed(graph power))[x;y].
Definition Tower x y:=napps(NClosed(graph tower))[x;y].
Definition constructor_args r:=args(NClosed(graph power))(NClosed(graph tower))r.
Definition use h:=napps h(map NVar[800;801;810;811;812;813]).
Definition recursive i:=match i with 40|41=>true|_=>false end.
Definition constructor_type r:=close(npis(constructor_args r)
 (conclusion(NClosed(graph power))(NClosed(graph tower))r))
 (ltac:(destruct r;reflexivity)).
Definition constructor r:=close(nlams(constructor_args r++fields)
 (napps(NVar(method r))(map(fun it=>let i:=fst it in
  if recursive i then use(NVar i)else NVar i)(constructor_args r))))
 (ltac:(destruct r;reflexivity)).
Definition constructor_rank r:=match r with power_zero|tower_zero=>10|_=>11 end.
Theorem graph_type_sorted:Typed ε graph_type(𝓤 4).
Proof. RkCheck.certify_with 1024. Qed.
Theorem graph_sorted k:Typed ε(graph k)graph_type.
Proof. destruct k;RkCheck.certify_with 4096. Qed.
Theorem constructor_type_sorted r:Typed ε(constructor_type r)(𝓤(constructor_rank r)).
Proof. destruct r;RkCheck.certify_with 8192. Qed.
Theorem constructor_typed r:Typed ε(constructor r)(constructor_type r).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  16384(constructor r)ε(constructor_type r)(constructor_rank r));
 [constructor|exact(constructor_type_sorted r)|].
 destruct r;vm_compute;reflexivity.
Qed.

(** Endpoint validity is derived by a common fold.  Padding is explicit:
    Pos has rank six, whereas both graph motives have exact rank eight. *)
Definition unit7 := close(NPi 90(NSort 6)(nArrow(NVar 90)(NVar 90)))eq_refl.
Definition star7 := close(nlams[(90,NSort 6);(91,NVar 90)](NVar 91))eq_refl.
Definition endpoint_motive := nlams[(10,C);(11,C)]
 (nArrow(NClosed unit7)(Pos(NVar 11))).
Definition endpoint_case r := nlams(args endpoint_motive endpoint_motive r++
 [(19,NClosed unit7)])
 (match r with
 |power_zero => NClosed pos_one
 |power_step => napps(NClosed(pos_step true))[NVar 11;NApp(NVar 40)(NVar 19)]
 |tower_zero => napps(NClosed(pos_step true))[One;NClosed pos_one]
 |tower_step => NApp(NVar 41)(NVar 19)
 end).
Definition endpoint_type k := close(npis
 [(0,C);(1,C);(2,napps(NClosed(graph k))[NVar 0;NVar 1])]
 (Pos(NVar 1)))(ltac:(destruct k;reflexivity)).
Definition endpoint k := close(nlams
 [(0,C);(1,C);(2,napps(NClosed(graph k))[NVar 0;NVar 1])]
 (NApp(napps(NVar 2)([endpoint_motive;endpoint_motive]++map endpoint_case rules))
 (NClosed star7)))(ltac:(destruct k;reflexivity)).
Theorem endpoint_type_sorted k:Typed ε(endpoint_type k)(𝓤 11).
Proof. destruct k;RkCheck.certify_with 8192. Qed.
Theorem endpoint_typed k:Typed ε(endpoint k)(endpoint_type k).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  32768(endpoint k)ε(endpoint_type k)11);
 [constructor|exact(endpoint_type_sorted k)|].
 destruct k;vm_compute;reflexivity.
Qed.

Definition input_motive := nlams[(10,C);(11,C)]
 (nArrow(NClosed unit7)(BranchingCarrier.BranchingCarrier.G(NVar 10))).
Definition input_case r := nlams(args input_motive input_motive r++[(19,NClosed unit7)])
 (match r with
 |power_zero|tower_zero => NClosed(BranchingCarrier.BranchingCarrier.gen_atom NZero)
 |power_step|tower_step =>napps(NClosed(succ_generation true))[NVar 10;NVar 12;NVar 30]
 end).
Definition input_type k:=close(npis
 [(0,C);(1,C);(2,napps(NClosed(graph k))[NVar 0;NVar 1])]
 (BranchingCarrier.BranchingCarrier.G(NVar 0)))(ltac:(destruct k;reflexivity)).
Definition input_generation k:=close(nlams
 [(0,C);(1,C);(2,napps(NClosed(graph k))[NVar 0;NVar 1])]
 (NApp(napps(NVar 2)([input_motive;input_motive]++map input_case rules))(NClosed star7)))
 (ltac:(destruct k;reflexivity)).
Theorem input_type_sorted k:Typed ε(input_type k)(𝓤 11).
Proof. destruct k;RkCheck.certify_with 8192. Qed.
Theorem input_generation_typed k:Typed ε(input_generation k)(input_type k).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  32768(input_generation k)ε(input_type k)11);
 [constructor|exact(input_type_sorted k)|].
 destruct k;vm_compute;reflexivity.
Qed.
End PositiveNormalizationNativeTower.
Print Assumptions PositiveNormalizationNativeTower.graph_type_sorted.
Print Assumptions PositiveNormalizationNativeTower.graph_sorted.
Print Assumptions PositiveNormalizationNativeTower.constructor_type_sorted.
Print Assumptions PositiveNormalizationNativeTower.constructor_typed.
Print Assumptions PositiveNormalizationNativeTower.endpoint_type_sorted.
Print Assumptions PositiveNormalizationNativeTower.endpoint_typed.
Print Assumptions PositiveNormalizationNativeTower.input_type_sorted.
Print Assumptions PositiveNormalizationNativeTower.input_generation_typed.
