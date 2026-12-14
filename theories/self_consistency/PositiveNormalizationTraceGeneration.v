(** Every positive checking trace constructs generation of its CERTIFICATE
    code. Term-label generation is not claimed: sort/variable trace leaves
    deliberately accept arbitrary label codes. Open the output Gen algebra
    before folding the checking trace, keeping the motive at exact rank U4. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck.
From PTSrk.SelfConsistency Require Import PositiveNormalizationNativeTrace
 BranchingCarrier InternalCarrier StructuralCodes SortedLambdaCheck.
Import ListNotations.
Module PositiveNormalizationTraceGeneration.
Import CommonCodes Core PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.
Definition result:=BranchingCarrier.BranchingCarrier.G(NVar 1).
Definition motive k:=nlams(indices k)(NApp(NVar 200)(NVar 1)).
Definition atom_value tag:=NVar(300+InternalCarrier.InternalCarrier.tag_number tag).
Definition pair_value x y px py:=napps(NVar 205)[x;y;px;py].
Definition unary_value tag x px:=pair_value(Atom tag)x(atom_value tag)px.
Definition binary_value tag x y px py:=unary_value tag
 (BranchingCarrier.BranchingCarrier.Node x y)(pair_value x y px py).
Definition case_body r:=match r with
 |n_atomic=>unary_value CVar(NVar 11)(NVar 40)
 |n_lambda=>binary_value CAbstraction(NVar 12)(NVar 13)(NVar 40)(NVar 41)
 |n_expand=>binary_value CConversion(NVar 11)(NVar 13)(NVar 40)(NVar 41)
 |a_sort|a_sort_variable_mismatch=>atom_value TSort
 |a_variable=>atom_value TVar
 |a_product=>binary_value TPi(NVar 12)(NVar 13)(NVar 40)(NVar 41)
 |a_application=>binary_value TApp(NVar 12)(NVar 13)(NVar 40)(NVar 41)
 |w_beta=>binary_value SContract(NVar 14)(NVar 15)(NVar 40)(NVar 41)
 |w_function=>unary_value SAppLeft(NVar 12)(NVar 40) end.
Definition method r:=nlams(args_from
 (NClosed ResourceSourceSubstitution.ResourceSourceSubstitution.substitution)
 (motive KN)(motive KA)(motive KW)r)(case_body r).
Definition inputs k:=indices k++[(5,napps(NClosed(trace k))(map(fun it=>NVar(fst it))(indices k)))].
Definition generation_type k:=close(npis(inputs k)result)(ltac:(destruct k;reflexivity)).
Definition generation k:=close(nlams(inputs k++BranchingCarrier.BranchingCarrier.gen_fields)
 (napps(NVar 5)([motive KN;motive KA;motive KW]++map method rules)))
 (ltac:(destruct k;reflexivity)).
Theorem generation_type_sorted k:Typed ε(generation_type k)(𝓤 17).
Proof. destruct k;RkCheck.certify_with 16384. Qed.
Theorem generation_typed k:Typed ε(generation k)(generation_type k).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  32768(generation k)ε(generation_type k)17);
 [constructor|apply generation_type_sorted|].
 destruct k;vm_compute;reflexivity.
Qed.
End PositiveNormalizationTraceGeneration.
Print Assumptions PositiveNormalizationTraceGeneration.generation_type_sorted.
Print Assumptions PositiveNormalizationTraceGeneration.generation_typed.
