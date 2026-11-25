(** Actual closed PTS syntax assembled over the existing execution histories.
    Each node applies its chosen method head to quoted stored fields, recursive
    child terms and explicit auxiliary terms. The bound charges every such
    term. This generic assembler has no typing or native-admission theorem. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes NamedBeta BranchingCarrier
 PositiveNormalizationSyntaxBounds PositiveNormalizationExecutionTrace
 PositiveNormalizationExecutionAccounting PositiveNormalizationTraceBounds
 PositiveNormalizationNativeDataBounds.
Import ListNotations.

Module PositiveNormalizationNativeAssemblyBounds.
Import PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
 PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
 PositiveNormalizationExecutionAccounting.PositiveNormalizationExecutionAccounting
 PositiveNormalizationTraceBounds.PositiveNormalizationTraceBounds
 PositiveNormalizationNativeDataBounds.PositiveNormalizationNativeDataBounds.

Fixpoint assemble(head:history->Term nat 0)(aux:history->list(Term nat 0))(h:history) :Term nat 0 :=
 match h with Call _ fs cs=>NamedBeta.NamedBeta.apply_spine(head h)
  (map BranchingCarrier.BranchingCarrier.quote fs++
   (fix go(xs:list history):list(Term nat 0):=
    match xs with []=>[]|c::cs=>assemble head aux c::go cs end)cs++aux h)
 end.
Fixpoint auxiliary_weight(aux:history->list(Term nat 0))(h:history) :nat :=
 match h with Call _ _ cs=>terms_weight(aux h)+
  (fix go(xs:list history):nat:=
   match xs with []=>0|c::cs=>auxiliary_weight aux c+go cs end)cs
 end.

Lemma terms_weight_append n(xs ys:list(Term nat n)) :
 terms_weight(xs++ys)=terms_weight xs+terms_weight ys.
Proof. unfold terms_weight;induction xs;cbn[List.app fold_right];[lia|rewrite IHxs;lia]. Qed.
Lemma terms_weight_length n(xs:list(Term nat n)) :length xs<=terms_weight xs.
Proof.
 unfold terms_weight;induction xs as[|x xs IH];cbn[fold_right length]in *;[lia|].
 pose proof(encoding_positive _ x);lia.
Qed.
Lemma quoted_fields_weight fs :
 terms_weight(map BranchingCarrier.BranchingCarrier.quote fs)<=quote_constant*fields_volume fs.
Proof.
 unfold terms_weight,fields_volume;induction fs as[|f fs IH];cbn[map fold_right]in *;[lia|].
 pose proof(quote_size f);nia.
Qed.

Theorem assemble_size head aux D :
 (forall h,encodingSize(head h)<=D) ->forall h,
 encodingSize(assemble head aux h)+1<=
 (D+1)*history_calls h+(quote_constant+1)*history_volume h+2*auxiliary_weight aux h.
Proof.
 intro HD;apply history_induction;intros k fs cs IH.
 assert(HChildren:length cs+terms_weight(map(assemble head aux)cs)<=
  (D+1)*fold_right(fun h z=>history_calls h+z)0 cs+
  (quote_constant+1)*fold_right(fun h z=>history_volume h+z)0 cs+
  2*fold_right(fun h z=>auxiliary_weight aux h+z)0 cs).
 { induction IH as[|c cs HC HT IH];unfold terms_weight in *;cbn[length map fold_right]in *;nia. }
 pose proof(HD(Call k fs cs))as HHead.
 pose proof(quoted_fields_weight fs)as HF.
 pose proof(fields_positive fs)as HFL.
 pose proof(terms_weight_length _ (aux(Call k fs cs)))as HAL.
 change(encodingSize(NamedBeta.NamedBeta.apply_spine(head(Call k fs cs))
   (map BranchingCarrier.BranchingCarrier.quote fs++map(assemble head aux)cs++aux(Call k fs cs)))+1<=
  (D+1)*(1+fold_right(fun h z=>history_calls h+z)0 cs)+
  (quote_constant+1)*(fields_volume fs+fold_right(fun h z=>history_volume h+z)0 cs)+
  2*(terms_weight(aux(Call k fs cs))+fold_right(fun h z=>auxiliary_weight aux h+z)0 cs)).
 rewrite apply_spine_size,!app_length,!map_length,!terms_weight_append.
 unfold fields_volume in *;nia.
Qed.

Theorem auxiliary_weight_bound aux A :
 (forall h,terms_weight(aux h)<=A) ->forall h,auxiliary_weight aux h<=A*history_calls h.
Proof.
 intro HA;apply history_induction;intros k fs cs IH.
 assert(HChildren:fold_right(fun h z=>auxiliary_weight aux h+z)0 cs<=
  A*fold_right(fun h z=>history_calls h+z)0 cs).
 { induction IH as[|c cs HC HT IH];cbn[fold_right]in *;nia. }
 pose proof(HA(Call k fs cs)).
 change(terms_weight(aux(Call k fs cs))+fold_right(fun h z=>auxiliary_weight aux h+z)0 cs<=
  A*(1+fold_right(fun h z=>history_calls h+z)0 cs));nia.
Qed.

Corollary assemble_peak_size head aux D A h R :
 (forall x,encodingSize(head x)<=D) ->
 (forall x,terms_weight(aux x)<=A) ->history_peak h<=R ->
 encodingSize(assemble head aux h)<=history_calls h*(D+1+(quote_constant+1)*R+2*A).
Proof.
 intros HD HA HR;pose proof(assemble_size head aux D HD h)as HS.
 pose proof(auxiliary_weight_bound aux A HA h)as HW.
 pose proof(history_volume_cap h R HR)as HV;nia.
Qed.

End PositiveNormalizationNativeAssemblyBounds.
Print Assumptions PositiveNormalizationNativeAssemblyBounds.assemble_size.
Print Assumptions PositiveNormalizationNativeAssemblyBounds.auxiliary_weight_bound.
Print Assumptions PositiveNormalizationNativeAssemblyBounds.assemble_peak_size.
