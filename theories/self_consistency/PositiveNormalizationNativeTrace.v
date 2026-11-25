(** Native execution traces for the finite positive-certificate checker.
    The three mutually folded families retain literal term/certificate codes
    and Boolean answers. They have motive U4 and fibre U16. In particular,
    an answer is NOT a validity field: the sort/variable mismatch returns
    false, and recursive rules propagate arbitrary traced Boolean answers.

    W records a successful literal witness_target computation, even when its
    normalization checks return false. Beta uses independent original source
    substitution, including annotations; no output normalization premise is
    stored. This partial trace interface includes all nine positive grammar
    constructors and one rejecting shape. It does not assert total trace
    availability, raw decoding/scope, or native source admission. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceSourceSubstitution
  GuardedTables InternalComparisonFolds SortedLambdaCheck.
Import ListNotations.

Module PositiveNormalizationNativeTrace.
Import CommonCodes Core Structural.

Definition C := BranchingCarrier.BranchingCarrier.C.
Definition B := NClosed GuardedTables.GuardedTables.boolean.
Definition Atom t := NClosed(BranchingCarrier.BranchingCarrier.atom t).
Definition Unary t x := BranchingCarrier.BranchingCarrier.Node(Atom t)x.
Definition Binary t x y := Unary t(BranchingCarrier.BranchingCarrier.Node x y).
Definition And b c := napps(NClosed InternalComparisonFolds.InternalComparisonFolds.conjunction)[b;c].

Inductive kind := KN | KA | KW.
Definition indices k := match k with
 | KN | KA => [(0,C);(1,C);(2,B)]
 | KW => [(0,C);(1,C);(2,C);(3,B)] end.
Definition predicate k := npis(indices k)(NSort 4).
Definition predicate_name k := match k with KN=>800|KA=>801|KW=>802 end.
Definition choose (pn pa pw:named) k := match k with KN=>pn|KA=>pa|KW=>pw end.

Inductive rule := n_atomic | n_lambda | n_expand | a_sort | a_variable
  | a_product | a_application | w_beta | w_function | a_sort_variable_mismatch.
Definition rule_kind r := match r with
 |n_atomic|n_lambda|n_expand=>KN
 |a_sort|a_variable|a_product|a_application|a_sort_variable_mismatch=>KA
 |w_beta|w_function=>KW end.
Definition method r := match r with
 |n_atomic=>810|n_lambda=>811|n_expand=>812|a_sort=>813|a_variable=>814
 |a_product=>815|a_application=>816|w_beta=>817|w_function=>818
 |a_sort_variable_mismatch=>819 end.
Definition rules := [n_atomic;n_lambda;n_expand;a_sort;a_variable;
  a_product;a_application;w_beta;w_function;a_sort_variable_mismatch].

Definition args_from subst pn pa pw r := match r with
 | n_atomic => [(10,C);(11,C);(12,B);
     (40,napps pa[NVar 10;NVar 11;NVar 12])]
 | n_lambda | a_product => [(10,C);(11,C);(12,C);(13,C);(14,B);(15,B);
     (40,napps pn[NVar 10;NVar 12;NVar 14]);
     (41,napps pn[NVar 11;NVar 13;NVar 15])]
 | n_expand => [(10,C);(11,C);(12,C);(13,C);(14,B);(15,B);
     (40,napps pw[NVar 10;NVar 11;NVar 12;NVar 14]);
     (41,napps pn[NVar 12;NVar 13;NVar 15])]
 | a_sort | a_variable | a_sort_variable_mismatch => [(10,C)]
 | a_application => [(10,C);(11,C);(12,C);(13,C);(14,B);(15,B);
     (40,napps pa[NVar 10;NVar 12;NVar 14]);
     (41,napps pn[NVar 11;NVar 13;NVar 15])]
 | w_beta => [(10,C);(11,C);(12,C);(13,C);(14,C);(15,C);(16,B);(17,B);
     (30,napps subst[Atom NZero;NVar 12;NVar 11;NVar 13]);
     (40,napps pn[NVar 10;NVar 14;NVar 16]);
     (41,napps pn[NVar 12;NVar 15;NVar 17])]
 | w_function => [(10,C);(11,C);(12,C);(13,C);(14,B);
     (40,napps pw[NVar 10;NVar 12;NVar 13;NVar 14])]
 end.
Definition result_indices r := match r with
 | n_atomic => [NVar 10;Unary CVar(NVar 11);NVar 12]
 | n_lambda => [Binary TLam(NVar 10)(NVar 11);
     Binary CAbstraction(NVar 12)(NVar 13);And(NVar 14)(NVar 15)]
 | n_expand => [NVar 10;Binary CConversion(NVar 11)(NVar 13);
     And(NVar 14)(NVar 15)]
 | a_sort => [Unary TSort(NVar 10);Atom TSort;GuardedTables.GuardedTables.T]
 | a_variable => [Unary TVar(NVar 10);Atom TVar;GuardedTables.GuardedTables.T]
 | a_product => [Binary TPi(NVar 10)(NVar 11);
     Binary TPi(NVar 12)(NVar 13);And(NVar 14)(NVar 15)]
 | a_application => [Binary TApp(NVar 10)(NVar 11);
     Binary TApp(NVar 12)(NVar 13);And(NVar 14)(NVar 15)]
 | w_beta => [Binary TApp(Binary TLam(NVar 10)(NVar 11))(NVar 12);
     Binary SContract(NVar 14)(NVar 15);NVar 13;And(NVar 16)(NVar 17)]
 | w_function => [Binary TApp(NVar 10)(NVar 11);Unary SAppLeft(NVar 12);
     Binary TApp(NVar 13)(NVar 11);NVar 14]
 | a_sort_variable_mismatch =>
     [Unary TVar(NVar 10);Atom TSort;GuardedTables.GuardedTables.F]
 end.
Definition conclusion pn pa pw r :=
  napps(choose pn pa pw(rule_kind r))(result_indices r).
Definition fields_from subst :=
  [(800,predicate KN);(801,predicate KA);(802,predicate KW)] ++
  map(fun r=>(method r,npis(args_from subst(NVar 800)(NVar 801)(NVar 802)r)
    (conclusion(NVar 800)(NVar 801)(NVar 802)r)))rules.
Definition fields := fields_from(NClosed ResourceSourceSubstitution.ResourceSourceSubstitution.substitution).
Definition trace_template k subst := nlams(indices k)
  (npis(fields_from subst)(napps(NVar(predicate_name k))(map(fun it=>NVar(fst it))(indices k)))).
Definition trace_type k := close(npis(indices k)(NSort 16))
  (ltac:(destruct k;reflexivity)).
Definition trace k := close(trace_template k
  (NClosed ResourceSourceSubstitution.ResourceSourceSubstitution.substitution))
  (ltac:(destruct k;reflexivity)).
Definition N t d b := napps(NClosed(trace KN))[t;d;b].
Definition A t d b := napps(NClosed(trace KA))[t;d;b].
Definition W t d target b := napps(NClosed(trace KW))[t;d;target;b].
Definition use h := napps h(map NVar[800;801;802;810;811;812;813;814;815;816;817;818;819]).
Definition recursive r i := match r,i with
 |n_atomic,40|n_lambda,40|n_lambda,41|n_expand,40|n_expand,41
 |a_product,40|a_product,41|a_application,40|a_application,41
 |w_beta,40|w_beta,41|w_function,40=>true|_,_=>false end.
Definition constructor_args r := args_from
  (NClosed ResourceSourceSubstitution.ResourceSourceSubstitution.substitution)
  (NClosed(trace KN))(NClosed(trace KA))(NClosed(trace KW))r.
Definition constructor_type r := close(npis(constructor_args r)
  (conclusion(NClosed(trace KN))(NClosed(trace KA))(NClosed(trace KW))r))
  (ltac:(destruct r;reflexivity)).
Definition constructor r := close(nlams(constructor_args r++fields)
  (napps(NVar(method r))(map(fun it=>let i:=fst it in
     if recursive r i then use(NVar i)else NVar i)(constructor_args r))))
  (ltac:(destruct r;reflexivity)).
Definition constructor_rank r := match r with
 |a_sort|a_variable|a_sort_variable_mismatch=>16|_=>17 end.

Theorem trace_type_sorted k : Typed ε(trace_type k)(𝓤 4).
Proof. destruct k;RkCheck.certify_with 1024. Qed.
Theorem trace_sorted k : Typed ε(trace k)(trace_type k).
Proof. destruct k;RkCheck.certify_with 8192. Qed.
Theorem constructor_type_sorted r : Typed ε(constructor_type r)(𝓤(constructor_rank r)).
Proof. destruct r;RkCheck.certify_with 8192. Qed.
Theorem constructor_typed r : Typed ε(constructor r)(constructor_type r).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
   16384(constructor r)ε(constructor_type r)(constructor_rank r));
   [constructor|exact(constructor_type_sorted r)|].
 destruct r;vm_compute;reflexivity.
Qed.

End PositiveNormalizationNativeTrace.
Print Assumptions PositiveNormalizationNativeTrace.trace_sorted.
Print Assumptions PositiveNormalizationNativeTrace.constructor_type_sorted.
Print Assumptions PositiveNormalizationNativeTrace.constructor_typed.
