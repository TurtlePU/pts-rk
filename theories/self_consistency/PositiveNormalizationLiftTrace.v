(** Joint positive-check/source-lift histories. Certificate data and Boolean
    answers are unchanged. No endpoint checking trace or Holds proof is a
    constructor field. The beta clause records independent checked raw source
    operations forming the substitution/lift square; it does not construct
    that square from arbitrary separate Church witnesses. Standard availability
    of the square is a separate original-syntax realization obligation.

    These histories are not a generic transport from arbitrary independent
    Lift and NativeTrace inhabitants. Their structured input retains the
    matching checking clauses and raw operation data needed by the fold. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes PositiveNormalizationNativeTrace
  ResourceSourceLift ResourceSourceSubstitution SortedLambdaCheck.
Import ListNotations.

Module PositiveNormalizationLiftTrace.
Import CommonCodes Core Structural
  PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.

Definition Num x := ResourceSourceLiftBinary.ResourceSourceLiftBinary.Num x.
Definition Succ x y := ResourceSourceLiftBinary.ResourceSourceLiftBinary.Succ x y.
Definition IndexLift k i j := ResourceSourceLiftIndex.ResourceSourceLiftIndex.Lift k i j.
Definition Lift k t u := ResourceSourceLift.ResourceSourceLift.Lift k t u.
Definition Subst k v t u := ResourceSourceSubstitution.ResourceSourceSubstitution.Subst k v t u.
Definition indices k := match k with
 |KN|KA=>[(0,C);(1,C);(2,C);(3,C);(4,B)]
 |KW=>[(0,C);(1,C);(2,C);(3,C);(4,C);(5,C);(6,B)] end.
Definition predicate k := npis(indices k)(NSort 4).
Definition predicate_name k := match k with KN=>900|KA=>901|KW=>902 end.
Definition method r := 100+PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.method r.
Definition atn p k t u d b := napps p[k;t;u;d;b].
Definition atw p k t u d v w b := napps p[k;t;u;d;v;w;b].

Definition args_from pn pa pw r := match r with
 |n_atomic=>[(10,C);(11,C);(12,C);(13,C);(14,B);
    (40,atn pa(NVar 10)(NVar 11)(NVar 12)(NVar 13)(NVar 14))]
 |n_lambda|a_product=>[(10,C);(11,C);(12,C);(13,C);(14,C);(15,C);
    (16,C);(17,C);(18,B);(19,B);(30,Succ(NVar 10)(NVar 11));
    (40,atn pn(NVar 10)(NVar 12)(NVar 13)(NVar 16)(NVar 18));
    (41,atn pn(NVar 11)(NVar 14)(NVar 15)(NVar 17)(NVar 19))]
 |n_expand=>[(10,C);(11,C);(12,C);(13,C);(14,C);(15,C);(16,C);(17,B);(18,B);
    (40,atw pw(NVar 10)(NVar 11)(NVar 12)(NVar 13)(NVar 14)(NVar 15)(NVar 17));
    (41,atn pn(NVar 10)(NVar 14)(NVar 15)(NVar 16)(NVar 18))]
 |a_sort=>[(10,C);(11,C);(30,Num(NVar 11))]
 |a_variable|a_sort_variable_mismatch=>[(10,C);(11,C);(12,C);
    (30,IndexLift(NVar 10)(NVar 11)(NVar 12))]
 |a_application=>[(10,C);(11,C);(12,C);(13,C);(14,C);(15,C);(16,C);(17,B);(18,B);
    (40,atn pa(NVar 10)(NVar 11)(NVar 12)(NVar 15)(NVar 17));
    (41,atn pn(NVar 10)(NVar 13)(NVar 14)(NVar 16)(NVar 18))]
 |w_beta=>[(10,C);(11,C);(12,C);(13,C);(14,C);(15,C);(16,C);(17,C);
    (18,C);(19,C);(20,C);(21,C);(22,B);(23,B);
    (30,Succ(NVar 10)(NVar 11));(31,Lift(NVar 11)(NVar 14)(NVar 15));
    (32,Subst(Atom NZero)(NVar 16)(NVar 14)(NVar 18));
    (33,Subst(Atom NZero)(NVar 17)(NVar 15)(NVar 19));
    (34,Lift(NVar 10)(NVar 18)(NVar 19));
    (40,atn pn(NVar 10)(NVar 12)(NVar 13)(NVar 20)(NVar 22));
    (41,atn pn(NVar 10)(NVar 16)(NVar 17)(NVar 21)(NVar 23))]
 |w_function=>[(10,C);(11,C);(12,C);(13,C);(14,C);(15,C);(16,C);(17,C);(18,B);
    (30,Lift(NVar 10)(NVar 13)(NVar 14));
    (40,atw pw(NVar 10)(NVar 11)(NVar 12)(NVar 15)(NVar 16)(NVar 17)(NVar 18))]
 end.
Definition result_indices r := match r with
 |n_atomic=>[NVar 10;NVar 11;NVar 12;Unary CVar(NVar 13);NVar 14]
 |n_lambda=>[NVar 10;Binary TLam(NVar 12)(NVar 14);Binary TLam(NVar 13)(NVar 15);
    Binary CAbstraction(NVar 16)(NVar 17);And(NVar 18)(NVar 19)]
 |n_expand=>[NVar 10;NVar 11;NVar 12;Binary CConversion(NVar 13)(NVar 16);And(NVar 17)(NVar 18)]
 |a_sort=>[NVar 10;Unary TSort(NVar 11);Unary TSort(NVar 11);Atom TSort;GuardedTables.GuardedTables.T]
 |a_variable=>[NVar 10;Unary TVar(NVar 11);Unary TVar(NVar 12);Atom TVar;GuardedTables.GuardedTables.T]
 |a_product=>[NVar 10;Binary TPi(NVar 12)(NVar 14);Binary TPi(NVar 13)(NVar 15);
    Binary TPi(NVar 16)(NVar 17);And(NVar 18)(NVar 19)]
 |a_application=>[NVar 10;Binary TApp(NVar 11)(NVar 13);Binary TApp(NVar 12)(NVar 14);
    Binary TApp(NVar 15)(NVar 16);And(NVar 17)(NVar 18)]
 |w_beta=>[NVar 10;Binary TApp(Binary TLam(NVar 12)(NVar 14))(NVar 16);
    Binary TApp(Binary TLam(NVar 13)(NVar 15))(NVar 17);
    Binary SContract(NVar 20)(NVar 21);NVar 18;NVar 19;And(NVar 22)(NVar 23)]
 |w_function=>[NVar 10;Binary TApp(NVar 11)(NVar 13);Binary TApp(NVar 12)(NVar 14);
    Unary SAppLeft(NVar 15);Binary TApp(NVar 16)(NVar 13);Binary TApp(NVar 17)(NVar 14);NVar 18]
 |a_sort_variable_mismatch=>[NVar 10;Unary TVar(NVar 11);Unary TVar(NVar 12);Atom TSort;GuardedTables.GuardedTables.F]
 end.
Definition conclusion pn pa pw r := napps(choose pn pa pw(rule_kind r))(result_indices r).
Definition fields := [(900,predicate KN);(901,predicate KA);(902,predicate KW)] ++
 map(fun r=>(method r,npis(args_from(NVar 900)(NVar 901)(NVar 902)r)
   (conclusion(NVar 900)(NVar 901)(NVar 902)r)))rules.
Definition trace_type k := close(npis(indices k)(NSort 16))(ltac:(destruct k;reflexivity)).
Definition trace k := close(nlams(indices k)(npis fields
 (napps(NVar(predicate_name k))(map(fun it=>NVar(fst it))(indices k)))))
 (ltac:(destruct k;reflexivity)).
Definition LN k t u d b := atn(NClosed(trace KN))k t u d b.
Definition LA k t u d b := atn(NClosed(trace KA))k t u d b.
Definition LW k t u d v w b := atw(NClosed(trace KW))k t u d v w b.
Definition use h := napps h(map NVar[900;901;902;910;911;912;913;914;915;916;917;918;919]).
Definition constructor_args r := args_from(NClosed(trace KN))(NClosed(trace KA))(NClosed(trace KW))r.
Definition constructor_type r := close(npis(constructor_args r)
 (conclusion(NClosed(trace KN))(NClosed(trace KA))(NClosed(trace KW))r))
 (ltac:(destruct r;reflexivity)).
Definition constructor r := close(nlams(constructor_args r++fields)
 (napps(NVar(method r))(map(fun it=>let i:=fst it in
   if recursive r i then use(NVar i)else NVar i)(constructor_args r))))
 (ltac:(destruct r;reflexivity)).

Theorem trace_type_sorted k : Typed ε(trace_type k)(𝓤 4).
Proof. destruct k;RkCheck.certify_with 2048. Qed.
Theorem trace_sorted k : Typed ε(trace k)(trace_type k).
Proof. destruct k;RkCheck.certify_with 16384. Qed.
Theorem constructor_type_sorted r : Typed ε(constructor_type r)(𝓤(constructor_rank r)).
Proof. destruct r;RkCheck.certify_with 16384. Qed.
Theorem constructor_typed r : Typed ε(constructor r)(constructor_type r).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  32768(constructor r)ε(constructor_type r)(constructor_rank r));
  [constructor|exact(constructor_type_sorted r)|].
 destruct r;vm_compute;reflexivity.
Qed.
End PositiveNormalizationLiftTrace.
Print Assumptions PositiveNormalizationLiftTrace.trace_sorted.
Print Assumptions PositiveNormalizationLiftTrace.constructor_type_sorted.
Print Assumptions PositiveNormalizationLiftTrace.constructor_typed.
