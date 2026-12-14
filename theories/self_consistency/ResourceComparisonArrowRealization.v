(** Standard raw instantiation of the empty-arrow wrapper. Agreement with the
    comparator is proved only for quoted children, not arbitrary Trace fields. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceComparisonArrow
 ResourceComparisonRealization CodeComparisonRealization CheckerComparisons NamedTemplates NamedBeta.
Import ListNotations.
Module ResourceComparisonArrowRealization.
Import CommonCodes Core Structural.
Definition raw_arrow x := Pair(Atom TPi)(Pair(Atom GEmpty)x).
Lemma raw_comparison x y : CheckerComparisons.CheckerComparisons.code_eqb(raw_arrow x)(raw_arrow y)=CheckerComparisons.CheckerComparisons.code_eqb x y.
Proof. reflexivity. Qed.
Definition arrow_term x := BranchingCarrier.BranchingCarrier.PairTerm(BranchingCarrier.BranchingCarrier.atom TPi)(BranchingCarrier.BranchingCarrier.PairTerm(BranchingCarrier.BranchingCarrier.atom GEmpty)x).
Definition fixed_result_term t := app(InternalCodeComparison.InternalCodeComparison.is_atom t)(ResourceCarrierBridge.ResourceCarrierBridge.down_at(BranchingCarrier.BranchingCarrier.atom t)).
Definition fixed_zip_term t := app(InternalCodeComparison.InternalCodeComparison.atom_zip t)(ResourceCarrierBridge.ResourceCarrierBridge.down_at(BranchingCarrier.BranchingCarrier.atom t)).
Definition pair_zip_term a b c d z w := NamedBeta.NamedBeta.apply_spine InternalCodeComparison.InternalCodeComparison.pair_pair_zip
 [ResourceCarrierBridge.ResourceCarrierBridge.down_at a;ResourceCarrierBridge.ResourceCarrierBridge.down_at b;ResourceCarrierBridge.ResourceCarrierBridge.down_at c;ResourceCarrierBridge.ResourceCarrierBridge.down_at d;z;w].
Definition zip_term x y z := pair_zip_term
 (BranchingCarrier.BranchingCarrier.atom TPi)(BranchingCarrier.BranchingCarrier.PairTerm(BranchingCarrier.BranchingCarrier.atom GEmpty)x)
 (BranchingCarrier.BranchingCarrier.atom TPi)(BranchingCarrier.BranchingCarrier.PairTerm(BranchingCarrier.BranchingCarrier.atom GEmpty)y)
 (fixed_zip_term TPi)(pair_zip_term(BranchingCarrier.BranchingCarrier.atom GEmpty)x(BranchingCarrier.BranchingCarrier.atom GEmpty)y(fixed_zip_term GEmpty)z).
Definition result_term b := app(app InternalCodeComparison.InternalCodeComparison.conjunction(fixed_result_term TPi))
 (app(app InternalCodeComparison.InternalCodeComparison.conjunction(fixed_result_term GEmpty))b).
Definition trace_term x y z b := ResourceComparisonRealization.ResourceComparisonRealization.TraceTerm(arrow_term x)(arrow_term y)(zip_term x y z)(result_term b).
Definition application x y z b h := NamedBeta.NamedBeta.apply_spine ResourceComparisonArrow.ResourceComparisonArrow.wrap_trace[x;y;z;b;h].
Ltac evaluate_result :=
 cbn[ResourceComparisonArrow.ResourceComparisonArrow.conclusion ResourceComparisonArrow.ResourceComparisonArrow.EmptyArrow ResourceComparisonArrow.ResourceComparisonArrow.wrapped_zip ResourceComparisonArrow.ResourceComparisonArrow.wrapped_result ResourceComparisonArrow.ResourceComparisonArrow.fixed_zip ResourceComparisonArrow.ResourceComparisonArrow.fixed_result
 arrow_term zip_term pair_zip_term result_term fixed_result_term fixed_zip_term trace_term];
 ResourceComparisonRealization.ResourceComparisonRealization.evaluate_result.
Lemma application_typed x y z b h :
 Typed ε x BranchingCarrier.BranchingCarrier.carrier -> Typed ε y BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε z(ResourceComparisonRealization.ResourceComparisonRealization.ZipTerm x y) -> Typed ε b GuardedTables.GuardedTables.boolean ->
 Typed ε h(ResourceComparisonRealization.ResourceComparisonRealization.TraceTerm x y z b) ->
 Typed ε(application x y z b h)(trace_term x y z b).
Proof.
 intros Hx Hy Hz Hb Hh;unfold application.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=ResourceComparisonArrow.ResourceComparisonArrow.inputs)(e:=NamedTemplates.NamedTemplates.names [])
 (F:=ResourceComparisonArrow.ResourceComparisonArrow.wrap_trace_type)(body:=ResourceComparisonArrow.ResourceComparisonArrow.conclusion(NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace)).
 - unfold ResourceComparisonArrow.ResourceComparisonArrow.inputs,ResourceComparisonArrow.ResourceComparisonArrow.inputs_from,ResourceComparisonOperations.ResourceComparisonOperations.indices;cbn[List.app].
   eapply NamedBeta.NamedBeta.named_spine_cons;[reflexivity|exact Hx|].
   eapply NamedBeta.NamedBeta.named_spine_cons;[reflexivity|exact Hy|].
   eapply NamedBeta.NamedBeta.named_spine_cons;[evaluate_result|exact Hz|].
   eapply NamedBeta.NamedBeta.named_spine_cons;[reflexivity|exact Hb|].
   eapply NamedBeta.NamedBeta.named_spine_cons;[evaluate_result|exact Hh|].
   constructor.
 - apply NamedTemplates.NamedTemplates.close_evaluate.
 - evaluate_result.
 - exact ResourceComparisonArrow.ResourceComparisonArrow.wrap_trace_typed.
Qed.
Lemma fixed_result_beta t : fixed_result_term t =ᵝ GuardedTables.GuardedTables.point true.
Proof.
 unfold fixed_result_term.
 transitivity(app(InternalCodeComparison.InternalCodeComparison.is_atom t)(InternalCarrier.InternalCarrier.atom t)).
 - apply beta_app;[reflexivity|exact(ResourceCarrierBridge.ResourceCarrierBridge.down_quote_beta(Atom t))].
 - rewrite <-(Nat.eqb_refl(InternalCarrier.InternalCarrier.tag_number t));apply InternalCodeComparison.InternalCodeComparison.is_atom_atom_beta.
Qed.
Lemma fixed_result_typed t : Typed ε(fixed_result_term t)GuardedTables.GuardedTables.boolean.
Proof. unfold fixed_result_term;eapply arrow_application;[apply InternalCodeComparison.InternalCodeComparison.is_atom_typed|apply ResourceCarrierBridge.ResourceCarrierBridge.down_application,BranchingCarrier.BranchingCarrier.atom_typed]. Qed.
Lemma result_term_typed b : Typed ε b GuardedTables.GuardedTables.boolean -> Typed ε(result_term b)GuardedTables.GuardedTables.boolean.
Proof.
 intro Hb;unfold result_term.
 eapply arrow_application;[eapply arrow_application;[exact InternalCodeComparison.InternalCodeComparison.conjunction_typed|apply fixed_result_typed]|].
 eapply arrow_application;[eapply arrow_application;[exact InternalCodeComparison.InternalCodeComparison.conjunction_typed|apply fixed_result_typed]|exact Hb].
Qed.

Theorem result_standard_beta x y :
 result_term(ResourceComparisonRealization.ResourceComparisonRealization.result x y) =ᵝ GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.code_eqb x y).
Proof.
 unfold result_term.
 transitivity(app(app InternalCodeComparison.InternalCodeComparison.conjunction(GuardedTables.GuardedTables.point true))
  (app(app InternalCodeComparison.InternalCodeComparison.conjunction(GuardedTables.GuardedTables.point true))(GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.code_eqb x y)))).
 - apply beta_app;[apply beta_app;[reflexivity|apply fixed_result_beta]|
   apply beta_app;[apply beta_app;[reflexivity|apply fixed_result_beta]|apply ResourceComparisonRealization.ResourceComparisonRealization.result_beta]].
 - transitivity(app(app InternalCodeComparison.InternalCodeComparison.conjunction(GuardedTables.GuardedTables.point true))(GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.code_eqb x y))).
   + apply beta_app;[reflexivity|exact(InternalCodeComparison.InternalCodeComparison.conjunction_beta true(CheckerComparisons.CheckerComparisons.code_eqb x y))].
   + exact(InternalCodeComparison.InternalCodeComparison.conjunction_beta true(CheckerComparisons.CheckerComparisons.code_eqb x y)).
Qed.
Theorem standard_comparator_agreement x y :
 result_term(ResourceComparisonRealization.ResourceComparisonRealization.result x y) =ᵝ ResourceComparisonRealization.ResourceComparisonRealization.result(raw_arrow x)(raw_arrow y).
Proof.
 transitivity(GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.code_eqb x y));[apply result_standard_beta|].
 symmetry;exact(ResourceComparisonRealization.ResourceComparisonRealization.result_beta(raw_arrow x)(raw_arrow y)).
Qed.
Definition witness x y := application(BranchingCarrier.BranchingCarrier.quote x)(BranchingCarrier.BranchingCarrier.quote y)(ResourceComparisonRealization.ResourceComparisonRealization.zip x y)(ResourceComparisonRealization.ResourceComparisonRealization.result x y)(ResourceComparisonRealization.ResourceComparisonRealization.witness x y).
Theorem witness_typed x y : Typed ε(witness x y)
 (trace_term(BranchingCarrier.BranchingCarrier.quote x)(BranchingCarrier.BranchingCarrier.quote y)(ResourceComparisonRealization.ResourceComparisonRealization.zip x y)(ResourceComparisonRealization.ResourceComparisonRealization.result x y)).
Proof.
 apply application_typed;[apply BranchingCarrier.BranchingCarrier.quote_typed|apply BranchingCarrier.BranchingCarrier.quote_typed|apply ResourceComparisonRealization.ResourceComparisonRealization.zip_typed|apply ResourceComparisonRealization.ResourceComparisonRealization.result_typed|apply ResourceComparisonRealization.ResourceComparisonRealization.witness_typed].
Qed.
Theorem all_raw_wrapped x y :
 Typed ε(witness x y)(trace_term(BranchingCarrier.BranchingCarrier.quote x)(BranchingCarrier.BranchingCarrier.quote y)(ResourceComparisonRealization.ResourceComparisonRealization.zip x y)(ResourceComparisonRealization.ResourceComparisonRealization.result x y)) /\
 result_term(ResourceComparisonRealization.ResourceComparisonRealization.result x y) =ᵝ ResourceComparisonRealization.ResourceComparisonRealization.result(raw_arrow x)(raw_arrow y).
Proof. split;[apply witness_typed|apply standard_comparator_agreement]. Qed.
End ResourceComparisonArrowRealization.
Print Assumptions ResourceComparisonArrowRealization.application_typed.
Print Assumptions ResourceComparisonArrowRealization.witness_typed.
Print Assumptions ResourceComparisonArrowRealization.standard_comparator_agreement.
Print Assumptions ResourceComparisonArrowRealization.all_raw_wrapped.

