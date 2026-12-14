(** Actual finite chains for all iteration counts. The single chosen literal
    residual is shared by every zero-cutoff step; no target graph is supplied. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes
  ResourceAnalysisLiftChainConstructors ResourceAnalysisLiftUniformRealization
  ResourceSourceLiftBinaryRealization NamedBeta NamedTemplates.
Import ListNotations.
Module ResourceAnalysisLiftChainRealization.
Import CommonCodes Core Structural BranchingCarrier.BranchingCarrier.

Definition ChainAt selected k source target proof G D A p :=
 NamedBeta.NamedBeta.apply_spine ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.family
 [quote(encode_nat selected);quote(encode_nat k);quote source;quote target;quote proof;
  quote(ResourceContextOperations.ResourceContextOperations.encode_context G);
  quote(ResourceContextOperations.ResourceContextOperations.encode_context D);quote A;p].
Definition zero_witness selected source proof G A p :=
 NamedBeta.NamedBeta.apply_spine ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.zero
 [quote(encode_nat selected);quote source;quote proof;
  quote(ResourceContextOperations.ResourceContextOperations.encode_context G);quote A;p].
Definition step_witness selected k source middle target proof G D F A p previous edge :=
 NamedBeta.NamedBeta.apply_spine ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.step
 [quote(encode_nat selected);quote(encode_nat k);quote(encode_nat(S k));
  quote source;quote middle;quote target;quote proof;
  quote(ResourceContextOperations.ResourceContextOperations.encode_context G);
  quote(ResourceContextOperations.ResourceContextOperations.encode_context D);
  quote(ResourceContextOperations.ResourceContextOperations.encode_context F);quote A;p;
  ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_successor_witness k;
  previous;edge].

Ltac evaluate_field :=
 cbn[ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.args
   ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.args_from
   ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.step_args_from
   ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.step_codes
   ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.zero_args
   ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.local_family
   ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.At
   ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.C
   ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.E
   ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.Zero
   ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.result
   ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.zero_result
   ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.step_result
   ResourceSourceLiftBinary.ResourceSourceLiftBinary.Succ
   ResourceSourceLiftBinary.ResourceSourceLiftBinary.Zero
   BranchingCarrier.BranchingCarrier.C
   ResourceExpressionValidity.ResourceExpressionValidity.E
   napps fold_left NamedBeta.NamedBeta.apply_spine
   NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update];
 try rewrite !lift_closed_zero;reflexivity.
Ltac supply_quote :=
 eapply NamedBeta.NamedBeta.named_spine_cons;[evaluate_field|apply quote_typed|].
Ltac supply_typed H :=
 eapply NamedBeta.NamedBeta.named_spine_cons;[evaluate_field|exact H|].

Theorem zero_witness_typed selected source proof G A p :
 Typed ε p InternalComparisonFolds.InternalComparisonFolds.expression ->
 Typed ε(zero_witness selected source proof G A p)
   (ChainAt selected 0 source source proof G G A p).
Proof.
 intro Hp;unfold zero_witness.
 eapply NamedBeta.NamedBeta.named_spine_application with
  (fields:=[(0,ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.C)]++
    ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.args false)
  (e:=fun _=>None)
  (F:=ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.constructor_type false)
  (body:=napps ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.local_family
    (ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.result false)).
 - cbn[ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.args
     ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.args_from
     ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.zero_args List.app].
   do 5 supply_quote;supply_typed Hp;constructor.
 - apply NamedTemplates.NamedTemplates.close_evaluate.
 - unfold ChainAt;evaluate_field.
 - apply ResourceAnalysisLiftChainConstructors.ResourceAnalysisLiftChainConstructors.constructor_typed.
Qed.
Theorem step_witness_typed selected k source middle target proof G D F A p previous edge :
 Typed ε p InternalComparisonFolds.InternalComparisonFolds.expression ->
 Typed ε previous(ChainAt selected k source middle proof G D A p) ->
 Typed ε edge(ResourceAnalysisLiftConstructorRealization.ResourceAnalysisLiftConstructorRealization.AnalysisAt
   selected 0 middle target proof D F A p) ->
 Typed ε(step_witness selected k source middle target proof G D F A p previous edge)
   (ChainAt selected(S k)source target proof G F A p).
Proof.
 intros Hp Hprevious Hedge;unfold step_witness.
 eapply NamedBeta.NamedBeta.named_spine_application with
  (fields:=[(0,ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.C)]++
    ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.args true)
  (e:=fun _=>None)
  (F:=ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.constructor_type true)
  (body:=napps ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.local_family
    (ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.result true)).
 - cbn[ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.args
     ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.args_from
     ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.step_args_from
     ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.step_codes List.app].
   do 11 supply_quote;supply_typed Hp.
   supply_typed(ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_successor_witness_typed k).
   supply_typed Hprevious;supply_typed Hedge;constructor.
 - apply NamedTemplates.NamedTemplates.close_evaluate.
 - unfold ChainAt;evaluate_field.
 - apply ResourceAnalysisLiftChainConstructors.ResourceAnalysisLiftChainConstructors.constructor_typed.
Qed.

Theorem standard_chain_realization selected n(u:Term nat n)q D A e :
 ResourceTypingAnalysis.ResourceTypingAnalysis.Analysis selected n u q D A e ->
 exists p,Typed ε p InternalComparisonFolds.InternalComparisonFolds.expression /\
 app InternalComparisonFolds.InternalComparisonFolds.evaluate p =ᵝ
   GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.eval e) /\
 forall k,exists h,Typed ε h(ChainAt selected k(encode_term u)
   (encode_term(ResourceSubstitutionTransform.ResourceSubstitutionTransform.lift_term k u))q D
   (ResourceSubstitutionSplice.ResourceSubstitutionSplice.lift_context k D)A p).
Proof.
 intro H;destruct(ResourceAnalysisLiftUniformRealization.ResourceAnalysisLiftUniformRealization.iterated_step_realization
   selected n u q D A e H)as[p[Hp[He Hsteps]]].
 exists p;split;[exact Hp|];split;[exact He|].
 intro k;induction k as[|k[previous Hprevious]].
 - exists(zero_witness selected(encode_term u)q D A p).
   rewrite ResourceSubstitutionSplice.ResourceSubstitutionSplice.lift_context_zero.
   now apply zero_witness_typed.
 - destruct(Hsteps k)as[edge Hedge].
   exists(step_witness selected k(encode_term u)
     (encode_term(ResourceSubstitutionTransform.ResourceSubstitutionTransform.lift_term k u))
     (encode_term(ResourceSubstitutionTransform.ResourceSubstitutionTransform.lift_term(S k)u))q D
     (ResourceSubstitutionSplice.ResourceSubstitutionSplice.lift_context k D)
     (ResourceSubstitutionSplice.ResourceSubstitutionSplice.lift_context(S k)D)A p previous edge).
   now apply step_witness_typed.
Qed.
End ResourceAnalysisLiftChainRealization.
Print Assumptions ResourceAnalysisLiftChainRealization.zero_witness_typed.
Print Assumptions ResourceAnalysisLiftChainRealization.step_witness_typed.
Print Assumptions ResourceAnalysisLiftChainRealization.standard_chain_realization.
