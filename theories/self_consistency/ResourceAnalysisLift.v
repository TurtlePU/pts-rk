(** Independent simultaneous source/context lifting for the operational
    resource analysis. The eight indices retain the literal proof, resource
    type and residual expression. No endpoint Analysis, Gen or Valid field is
    stored: both endpoint analyses are constructed by separate consumers. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceAnalysisNative ResourceSourceLift
  NamedInstantiation SortedLambdaCheck.
Import ListNotations.
Module ResourceAnalysisLift.
Import CommonCodes Core Structural ResourceAnalysisNative.ResourceAnalysisNative.
Definition lift_indices := [(1,C);(2,C);(3,C);(4,C);(5,C);(6,C);(7,C);(8,E.E)].
Definition lift_predicate := npis lift_indices(NSort 12).
Definition At p k m m' d g g' a e := napps p[k;m;m';d;g;g';a;e].
Definition lift_args_from trace p q r := match r with
 |constant=>[(40,C);(41,C);(42,CMP.Zip(NVar 41)(NVar 0));(43,GT.B);
   (44,ResourceSourceLiftBinary.ResourceSourceLiftBinary.Num(NVar 41));(45,napps trace[NVar 41;NVar 0;NVar 42;NVar 43])]
 |variable=>[(40,C);(41,C);(42,C);(43,C);
   (44,ResourceSourceLiftIndex.ResourceSourceLiftIndex.Lift(NVar 40)(NVar 41)(NVar 42));(45,BC.G(NVar 43))]
 |abstraction=>[(40,C);(41,C);(42,C);(43,C);(44,C);(45,C);(46,C);
   (47,C);(48,C);(49,C);(50,E.E);(51,C);(52,C);(53,C);
   (54,ResourceSourceLiftBinary.ResourceSourceLiftBinary.Succ(NVar 40)(NVar 41));(55,ResourceSourceLift.ResourceSourceLift.Lift(NVar 40)(NVar 42)(NVar 43));
   (56,At p(NVar 41)(NVar 44)(NVar 45)(NVar 46)(NVar 47)(NVar 48)(NVar 49)(NVar 50));
   (57,O.Bnd(NVar 47)(NVar 51));(58,O.Bnd(NVar 48)(NVar 51));
   (59,O.Out(NVar 47)(NVar 52));(60,O.Out(NVar 48)(NVar 53))]
 |application=>[(40,C);(41,C);(42,C);(43,C);(44,C);(45,C);(46,C);(47,C);
   (48,C);(49,C);(50,E.E);(51,C);(52,C);(53,C);(54,E.E);(55,C);(56,C);
   (57,At p(NVar 40)(NVar 41)(NVar 42)(NVar 45)(NVar 46)(NVar 47)
       (ArrowT(NVar 48)(NVar 49))(NVar 50));
   (58,At q(NVar 40)(NVar 43)(NVar 44)(NVar 48)(NVar 51)(NVar 52)(NVar 53)(NVar 54));
   (59,O.App(NVar 46)(NVar 52)(NVar 55));(60,O.App(NVar 47)(NVar 53)(NVar 56))]
 |nil=>[(40,C);(41,C);(42,C);(43,ResourceSourceLift.ResourceSourceLift.Lift(NVar 40)(NVar 41)(NVar 42))]
 |cons=>[(40,C);(41,C);(42,C);(43,C);(44,C);(45,C);(46,C);(47,C);(48,C);
   (49,C);(50,E.E);(51,C);(52,C);(53,E.E);(54,C);(55,C);
   (56,CMP.Zip(NVar 49)(NVar 43));(57,GT.B);
   (58,At p(NVar 40)(NVar 41)(NVar 42)(NVar 45)(NVar 47)(NVar 48)(NVar 49)(NVar 50));
   (59,At q(NVar 40)(NVar 41)(NVar 42)(NVar 44)(NVar 46)(NVar 51)(NVar 52)(NVar 53));
   (60,napps trace[NVar 49;NVar 43;NVar 56;NVar 57]);
   (61,O.App(NVar 47)(NVar 51)(NVar 54));(62,O.App(NVar 48)(NVar 52)(NVar 55))]
 end.
Definition lift_args := lift_args_from(NClosed CMP.trace).
Definition lift_result r := match r with
 |constant=>[NVar 40;Sort(NVar 41);Sort(NVar 41);RC;O.Nil;O.Nil;Ground;E.Leaf(NVar 43)]
 |variable=>[NVar 40;VariableNode(NVar 41);VariableNode(NVar 42);RVar(NVar 43);
    O.Cons(NVar 41)(NVar 43)O.Nil;O.Cons(NVar 42)(NVar 43)O.Nil;
    NVar 43;E.Leaf(T.Check true(NVar 43))]
 |abstraction=>[NVar 40;Lambda(NVar 42)(NVar 44);Lambda(NVar 43)(NVar 45);RAbs(NVar 46);
    NVar 52;NVar 53;ArrowT(NVar 51)(NVar 49);NVar 50]
 |application=>[NVar 40;Apply(NVar 41)(NVar 43);Apply(NVar 42)(NVar 44);
    RApp(NVar 45)(NVar 51);NVar 55;NVar 56;NVar 49;E.Both(NVar 50)(NVar 54)]
 |nil=>[NVar 40;NVar 41;NVar 42;O.Nil;O.Nil;O.Nil;O.Nil;E.True]
 |cons=>[NVar 40;NVar 41;NVar 42;O.TypeCons(NVar 43)(NVar 44);O.TypeCons(NVar 45)(NVar 46);
    NVar 54;NVar 55;E.Both(E.Both(NVar 50)(E.Leaf(NVar 57)))(NVar 53)]
 end.
Definition lift_conclusion p q r := napps(if is_args r then q else p)(lift_result r).
Definition lift_fields_from trace := [(20,lift_predicate);(21,lift_predicate)]++
 map(fun r=>(method r,npis(lift_args_from trace(NVar 20)(NVar 21)r)
   (lift_conclusion(NVar 20)(NVar 21)r)))rules.
Definition lift_fields := lift_fields_from(NClosed CMP.trace).
Definition graph_type := close(npis([(0,C)]++lift_indices)(NSort 14))eq_refl.
Definition graph_template (arguments:bool) trace := nlams([(0,C)]++lift_indices)
 (npis(lift_fields_from trace)(napps(NVar(if arguments then 21 else 20))(map NVar[1;2;3;4;5;6;7;8]))).
Definition graph (arguments:bool) := close(graph_template arguments(NClosed CMP.trace))
 (ltac:(destruct arguments;reflexivity)).
Definition family arguments := NApp(NClosed(graph arguments))(NVar 0).
Definition AnalysisLift s k m m' d g g' a e := napps(NClosed(graph false))[s;k;m;m';d;g;g';a;e].
Definition ArgumentsLift s k u u' As ds g g' e := napps(NClosed(graph true))[s;k;u;u';As;ds;g;g';e].
Definition recursive r i := match r,i with
 |abstraction,56|application,57|application,58|cons,58|cons,59=>true|_,_=>false end.
Definition constructor_type r := close(npis([(0,C)]++lift_args(family false)(family true)r)
 (lift_conclusion(family false)(family true)r))(ltac:(destruct r;reflexivity)).
Definition constructor r := close(nlams([(0,C)]++lift_args(family false)(family true)r++lift_fields)
 (napps(NVar(method r))(map(fun it=>let i:=fst it in
   if recursive r i then use(NVar i)else NVar i)(lift_args(family false)(family true)r))))
 (ltac:(destruct r;reflexivity)).
Definition constructor_rank r := match r with constant|variable|nil=>14|_=>15 end.
Theorem graph_type_sorted : Typed ε graph_type(𝓤 4).
Proof. RkCheck.certify_with 512. Qed.
Definition open_graph arguments : Term nat 1 :=
 match assemble(graph_template arguments(NVar 90))[90] with Some t=>t |None=>𝓤 0 end.
Lemma open_graph_typed arguments : Typed(ε & CMP.trace_type)(open_graph arguments)(lift_closed graph_type).
Proof. destruct arguments;RkCheck.certify_with 4096. Qed.
Theorem graph_sorted arguments : Typed ε(graph arguments)graph_type.
Proof.
 apply(NamedInstantiation.NamedInstantiation.instantiate_closed
   (graph_template arguments(NVar 90))90 CMP.trace CMP.trace_type
   (open_graph arguments)graph_type(graph arguments)).
 - destruct arguments;reflexivity.
 - destruct arguments;apply NamedTemplates.NamedTemplates.close_evaluate.
 - exact CMP.trace_sorted.
 - exact(open_graph_typed arguments).
Qed.
End ResourceAnalysisLift.
Print Assumptions ResourceAnalysisLift.graph_sorted.
