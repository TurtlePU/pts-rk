(** Every raw code has an actual diagonal traversal at the existing old
    quote_zip(A,A). Its observed result is the real comparator application,
    not a stored true answer. No Gen4-to-existential production is claimed. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceComparisonDiagonal
 ResourceComparisonDiagonalConstructors ResourceComparisonRealization NamedTemplates NamedBeta.
Import ListNotations.
Module ResourceComparisonDiagonalRealization.
Import CommonCodes Core Structural.
Definition zip A := ResourceComparisonRealization.ResourceComparisonRealization.zip A A.
Definition result A := NamedBeta.NamedBeta.apply_spine InternalCodeComparison.InternalCodeComparison.compare[ResourceCarrierBridge.ResourceCarrierBridge.down_at(BranchingCarrier.BranchingCarrier.quote A);ResourceCarrierBridge.ResourceCarrierBridge.down_at(BranchingCarrier.BranchingCarrier.quote A);zip A].
Definition DiagonalTerm := ResourceComparisonDiagonalConstructors.ResourceComparisonDiagonalConstructors.DiagonalTerm.
Lemma diagonal_convert x z z' h :
 Typed ε h(DiagonalTerm x z) -> Typed ε x BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε z'(ResourceComparisonRealization.ResourceComparisonRealization.ZipTerm x x) -> z =ᵝ z' -> Typed ε h(DiagonalTerm x z').
Proof.
 intros H Hx Hz E;eapply tConv;[exact H|apply ResourceComparisonDiagonalConstructors.ResourceComparisonDiagonalConstructors.diagonal_application_sorted;assumption|].
 unfold DiagonalTerm,ResourceComparisonDiagonalConstructors.ResourceComparisonDiagonalConstructors.DiagonalTerm;apply beta_app;[reflexivity|exact E].
Qed.
Ltac evaluate_result :=
 cbn[ResourceComparisonDiagonal.ResourceComparisonDiagonal.Diagonal ResourceComparisonOperations.ResourceComparisonOperations.Zip ResourceComparisonOperations.ResourceComparisonOperations.PairZip ResourceComparisonOperations.ResourceComparisonOperations.Down ResourceCarrierBridge.ResourceCarrierBridge.Down BranchingCarrier.BranchingCarrier.Node napps fold_left
 DiagonalTerm ResourceComparisonDiagonalConstructors.ResourceComparisonDiagonalConstructors.DiagonalTerm ResourceComparisonRealization.ResourceComparisonRealization.ZipTerm InternalCodeComparison.InternalCodeComparison.zip_at ResourceCarrierBridge.ResourceCarrierBridge.down_at BranchingCarrier.BranchingCarrier.PairTerm NamedBeta.NamedBeta.apply_spine];
 repeat first[apply ResourceComparisonRealization.ResourceComparisonRealization.evaluate_application0|apply ResourceComparisonRealization.ResourceComparisonRealization.evaluate_closed0|reflexivity].
Ltac named_argument H := eapply NamedBeta.NamedBeta.named_spine_cons;[|exact H|];[evaluate_result|].
Definition pair_application x y z w h k := NamedBeta.NamedBeta.apply_spine ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_pair[x;y;z;w;h;k].
Lemma pair_application_typed x y z w h k :
 Typed ε x BranchingCarrier.BranchingCarrier.carrier -> Typed ε y BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε z(ResourceComparisonRealization.ResourceComparisonRealization.ZipTerm x x) -> Typed ε w(ResourceComparisonRealization.ResourceComparisonRealization.ZipTerm y y) ->
 Typed ε h(DiagonalTerm x z) -> Typed ε k(DiagonalTerm y w) ->
 Typed ε(pair_application x y z w h k)
 (DiagonalTerm(BranchingCarrier.BranchingCarrier.PairTerm x y)
  (NamedBeta.NamedBeta.apply_spine InternalCodeComparison.InternalCodeComparison.pair_pair_zip[ResourceCarrierBridge.ResourceCarrierBridge.down_at x;ResourceCarrierBridge.ResourceCarrierBridge.down_at y;ResourceCarrierBridge.ResourceCarrierBridge.down_at x;ResourceCarrierBridge.ResourceCarrierBridge.down_at y;z;w])).
Proof.
 intros Hx Hy Hz Hw Hh Hk;unfold pair_application.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_pair_args)(e:=fun _=>None)
 (F:=ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_pair_type)
 (body:=ResourceComparisonDiagonal.ResourceComparisonDiagonal.Diagonal(BranchingCarrier.BranchingCarrier.Node(NVar 601)(NVar 602))
  (ResourceComparisonOperations.ResourceComparisonOperations.PairZip(NVar 601)(NVar 602)(NVar 601)(NVar 602)(NVar 603)(NVar 604))).
 - unfold ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_pair_args,ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_pair_data;cbn[List.app].
   named_argument Hx;named_argument Hy;named_argument Hz;named_argument Hw;named_argument Hh;named_argument Hk;constructor.
 - apply NamedTemplates.NamedTemplates.close_evaluate.
 - evaluate_result.
 - apply ResourceComparisonDiagonalConstructors.ResourceComparisonDiagonalConstructors.diagonal_pair_typed.
Qed.
Fixpoint witness(A:code):closed_term := match A with
 |Atom t=>ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_atom t
 |Pair a b=>pair_application(BranchingCarrier.BranchingCarrier.quote a)(BranchingCarrier.BranchingCarrier.quote b)(zip a)(zip b)(witness a)(witness b)
 end.
Theorem witness_typed A : Typed ε(witness A)(DiagonalTerm(BranchingCarrier.BranchingCarrier.quote A)(zip A)).
Proof.
 induction A as[t|a IHa b IHb].
 - eapply diagonal_convert with(z:=ResourceComparisonDiagonalConstructors.ResourceComparisonDiagonalConstructors.AtomZipTerm t);[|apply BranchingCarrier.BranchingCarrier.atom_typed|apply ResourceComparisonRealization.ResourceComparisonRealization.zip_typed|].
   + cbn[witness BranchingCarrier.BranchingCarrier.quote];unfold DiagonalTerm;rewrite <- ResourceComparisonDiagonalConstructors.ResourceComparisonDiagonalConstructors.diagonal_atom_type_term;apply ResourceComparisonDiagonalConstructors.ResourceComparisonDiagonalConstructors.diagonal_atom_typed.
   + unfold ResourceComparisonDiagonalConstructors.ResourceComparisonDiagonalConstructors.AtomZipTerm;apply beta_app;[reflexivity|exact(ResourceCarrierBridge.ResourceCarrierBridge.down_quote_beta(Atom t))].
 - cbn[witness BranchingCarrier.BranchingCarrier.quote];eapply diagonal_convert.
   + apply pair_application_typed;[apply BranchingCarrier.BranchingCarrier.quote_typed|apply BranchingCarrier.BranchingCarrier.quote_typed|apply ResourceComparisonRealization.ResourceComparisonRealization.zip_typed|apply ResourceComparisonRealization.ResourceComparisonRealization.zip_typed|exact IHa|exact IHb].
   + apply BranchingCarrier.BranchingCarrier.pair_application;apply BranchingCarrier.BranchingCarrier.quote_typed.
   + apply ResourceComparisonRealization.ResourceComparisonRealization.zip_typed.
   + unfold NamedBeta.NamedBeta.apply_spine;cbn[fold_left];apply beta_app;[|reflexivity];apply beta_app;[|reflexivity].
     apply beta_app;[apply beta_app;[apply beta_app;[apply beta_app;[reflexivity|
       apply ResourceCarrierBridge.ResourceCarrierBridge.down_quote_beta]|apply ResourceCarrierBridge.ResourceCarrierBridge.down_quote_beta]|apply ResourceCarrierBridge.ResourceCarrierBridge.down_quote_beta]|apply ResourceCarrierBridge.ResourceCarrierBridge.down_quote_beta].
Qed.
Theorem result_typed A : Typed ε(result A)GuardedTables.GuardedTables.boolean.
Proof.
 unfold result,NamedBeta.NamedBeta.apply_spine;cbn[fold_left].
 apply CodeComparisonRealization.CodeComparisonRealization.compare_application;
 [apply ResourceCarrierBridge.ResourceCarrierBridge.down_application,BranchingCarrier.BranchingCarrier.quote_typed|apply ResourceCarrierBridge.ResourceCarrierBridge.down_application,BranchingCarrier.BranchingCarrier.quote_typed|apply ResourceComparisonRealization.ResourceComparisonRealization.zip_typed].
Qed.
Theorem result_agrees A : result A =ᵝ ResourceComparisonRealization.ResourceComparisonRealization.result A A.
Proof.
 unfold result,ResourceComparisonRealization.ResourceComparisonRealization.result,CodeComparisonRealization.CodeComparisonRealization.comparison,
 InternalCodeComparison.InternalCodeComparison.compare_at,NamedBeta.NamedBeta.apply_spine;cbn[fold_left].
 apply beta_app;[|reflexivity];apply beta_app;
 [apply beta_app;[reflexivity|apply ResourceCarrierBridge.ResourceCarrierBridge.down_quote_beta]|apply ResourceCarrierBridge.ResourceCarrierBridge.down_quote_beta].
Qed.
Theorem result_beta A : result A =ᵝ GuardedTables.GuardedTables.point true.
Proof. etransitivity;[apply result_agrees|];rewrite <- (CheckerComparisons.CheckerComparisons.code_eqb_reflexive A);apply ResourceComparisonRealization.ResourceComparisonRealization.result_beta. Qed.
Theorem all_raw_diagonals A :
 Typed ε(BranchingCarrier.BranchingCarrier.quote A)BranchingCarrier.BranchingCarrier.carrier /\
 Typed ε(zip A)(ResourceComparisonRealization.ResourceComparisonRealization.ZipTerm(BranchingCarrier.BranchingCarrier.quote A)(BranchingCarrier.BranchingCarrier.quote A)) /\
 Typed ε(witness A)(DiagonalTerm(BranchingCarrier.BranchingCarrier.quote A)(zip A)) /\
 Typed ε(result A)GuardedTables.GuardedTables.boolean /\
 result A =ᵝ GuardedTables.GuardedTables.point true.
Proof. repeat split;[apply BranchingCarrier.BranchingCarrier.quote_typed|apply ResourceComparisonRealization.ResourceComparisonRealization.zip_typed|apply witness_typed|apply result_typed|apply result_beta]. Qed.
End ResourceComparisonDiagonalRealization.
Print Assumptions ResourceComparisonDiagonalRealization.witness_typed.
Print Assumptions ResourceComparisonDiagonalRealization.result_beta.
Print Assumptions ResourceComparisonDiagonalRealization.all_raw_diagonals.
