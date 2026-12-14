(** Original typing of the actual independent diagonal constructors.
    No truth, generation or comparison trace is a constructor premise. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq Preservation Reduction AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceComparisonDiagonal ResourceComparisonRealization
 NamedTemplates NamedBeta NamedInstantiation SortedLambdaCheck.
Import ListNotations.
Module ResourceComparisonDiagonalConstructors.
Import CommonCodes Core Structural.
Definition DiagonalTerm x z := app(app ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal x)z.
Definition AtomZipTerm t := app(InternalCodeComparison.InternalCodeComparison.atom_zip t)(ResourceCarrierBridge.ResourceCarrierBridge.down_at(BranchingCarrier.BranchingCarrier.atom t)).
Lemma atom_zip_typed t : Typed ε(AtomZipTerm t)(ResourceComparisonRealization.ResourceComparisonRealization.ZipTerm(BranchingCarrier.BranchingCarrier.atom t)(BranchingCarrier.BranchingCarrier.atom t)).
Proof.
 assert(H:Typed ε(AtomZipTerm t)(InternalCodeComparison.InternalCodeComparison.zip_at(InternalCarrier.InternalCarrier.atom t)(ResourceCarrierBridge.ResourceCarrierBridge.down_at(BranchingCarrier.BranchingCarrier.atom t)))).
 { unfold AtomZipTerm.
   eapply NamedBeta.NamedBeta.named_spine_application with(fields:=[(1,NClosed InternalCarrier.InternalCarrier.carrier)])(e:=fun _=>None)(args:=[ResourceCarrierBridge.ResourceCarrierBridge.down_at(BranchingCarrier.BranchingCarrier.atom t)])
     (body:=InternalCodeComparison.InternalCodeComparison.Zip(NClosed(InternalCarrier.InternalCarrier.atom t))(NVar 1))(F:=InternalCodeComparison.InternalCodeComparison.atom_zip_type t).
   - eapply NamedBeta.NamedBeta.named_spine_cons with(U:=InternalCarrier.InternalCarrier.carrier).
     + cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity.
     + apply ResourceCarrierBridge.ResourceCarrierBridge.down_application,BranchingCarrier.BranchingCarrier.atom_typed.
     + constructor.
   - destruct t;apply NamedTemplates.NamedTemplates.close_evaluate.
   - unfold InternalCodeComparison.InternalCodeComparison.Zip,InternalCodeComparison.InternalCodeComparison.zip_at,napps;cbn[fold_left];
     repeat first[apply ResourceComparisonRealization.ResourceComparisonRealization.evaluate_application0|apply ResourceComparisonRealization.ResourceComparisonRealization.evaluate_closed0|reflexivity].
   - apply InternalCodeComparison.InternalCodeComparison.atom_zip_typed. }
 eapply tConv;[exact H|apply ResourceComparisonRealization.ResourceComparisonRealization.zip_sorted;apply BranchingCarrier.BranchingCarrier.atom_typed|].
 unfold ResourceComparisonRealization.ResourceComparisonRealization.ZipTerm,InternalCodeComparison.InternalCodeComparison.zip_at;apply beta_app;[|reflexivity].
 apply beta_app;[reflexivity|symmetry;exact(ResourceCarrierBridge.ResourceCarrierBridge.down_quote_beta(StructuralCodes.Atom t))].
Qed.
Lemma diagonal_application_sorted x z :
 Typed ε x BranchingCarrier.BranchingCarrier.carrier -> Typed ε z(ResourceComparisonRealization.ResourceComparisonRealization.ZipTerm x x) -> Typed ε(DiagonalTerm x z)(𝓤 6).
Proof.
 intros Hx Hz;unfold DiagonalTerm.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_indices)(e:=fun _=>None)(args:=[x;z])
  (body:=NSort 6)(F:=ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_type).
 - unfold ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_indices;eapply NamedBeta.NamedBeta.named_spine_cons;[reflexivity|exact Hx|].
   eapply NamedBeta.NamedBeta.named_spine_cons;[reflexivity|exact Hz|];constructor.
 - apply NamedTemplates.NamedTemplates.close_evaluate.
 - reflexivity.
 - apply ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_sorted.
Qed.
Lemma closed_evaluation t ht u : NamedTemplates.NamedTemplates.evaluate t(NamedTemplates.NamedTemplates.names [])=Some u -> close t ht=u.
Proof. intro H;pose proof(NamedTemplates.NamedTemplates.close_evaluate t ht)as E;rewrite H in E;now injection E. Qed.
Lemma diagonal_atom_type_term t : ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_atom_type t=DiagonalTerm(BranchingCarrier.BranchingCarrier.atom t)(AtomZipTerm t).
Proof.
 unfold ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_atom_type;apply closed_evaluation.
 unfold ResourceComparisonDiagonal.ResourceComparisonDiagonal.Diagonal,ResourceComparisonOperations.ResourceComparisonOperations.AtomZip,ResourceComparisonOperations.ResourceComparisonOperations.Down,ResourceCarrierBridge.ResourceCarrierBridge.Down,DiagonalTerm,AtomZipTerm,napps;cbn[fold_left].
 repeat first[apply ResourceComparisonRealization.ResourceComparisonRealization.evaluate_application0|apply ResourceComparisonRealization.ResourceComparisonRealization.evaluate_closed0|reflexivity].
Qed.
Theorem diagonal_atom_type_sorted t : Typed ε(ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_atom_type t)(𝓤 6).
Proof.
 rewrite diagonal_atom_type_term.
 apply diagonal_application_sorted;[apply BranchingCarrier.BranchingCarrier.atom_typed|apply atom_zip_typed].
Qed.
Definition pair_target d := npis(ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_pair_data++
 [(605,napps d[NVar 601;NVar 603]);(606,napps d[NVar 602;NVar 604])])
 (napps d[BranchingCarrier.BranchingCarrier.Node(NVar 601)(NVar 602);
 ResourceComparisonOperations.ResourceComparisonOperations.PairZip(NVar 601)(NVar 602)(NVar 601)(NVar 602)(NVar 603)(NVar 604)]).
Definition open_pair_type : Term nat 1 := match assemble(pair_target(NVar 90))[90]with
 |Some t=>t|None=>𝓤 0 end.
Lemma open_pair_sorted : Typed(ε & ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_type)open_pair_type(𝓤 7).
Proof. RkCheck.certify_with 2048. Qed.
Theorem diagonal_pair_type_sorted : Typed ε ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_pair_type(𝓤 7).
Proof.
 eapply(NamedInstantiation.NamedInstantiation.instantiate_closed(pair_target(NVar 90))90
 ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_type open_pair_type(𝓤 7));
 [reflexivity|apply NamedTemplates.NamedTemplates.close_evaluate|exact ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_sorted|exact open_pair_sorted].
Qed.
Theorem diagonal_atom_typed t : Typed ε(ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_atom t)(ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_atom_type t).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 1024(ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_atom t)
 ε(ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_atom_type t)6);[constructor|apply diagonal_atom_type_sorted|].
 destruct t;time(vm_compute;reflexivity).
Qed.
Theorem diagonal_pair_typed : Typed ε ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_pair ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_pair_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 2048 ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_pair
 ε ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_pair_type 7);[constructor|apply diagonal_pair_type_sorted|].
 time(vm_compute;reflexivity).
Qed.
End ResourceComparisonDiagonalConstructors.
Print Assumptions ResourceComparisonDiagonalConstructors.diagonal_atom_typed.
Print Assumptions ResourceComparisonDiagonalConstructors.diagonal_pair_typed.
