(** Six positive operational rules, indexed by the literal source, proof,
    context, resource type and residual program. Scope is a SEPARATE guard:
    no variable-bound or original-PTS typing conclusion is claimed here.
    The selected constant is raw data; standard realization fixes it to a
    quoted natural, rather than inferring its numeral status from scope.
    Every comparison/context operation is supplied as an independent graph;
    neither acceptance nor output Boolean canonicality is a constructor field. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier
  ResourceContextOperationsNative ResourceComparisonOperations ResourceTypeAutomatonNative
  ResourceExpressionValidity NamedTemplates.
Import ListNotations.
Module ResourceAnalysisNative.
Import CommonCodes Core Structural.
Module BC := BranchingCarrier.BranchingCarrier.
Module O := ResourceContextOperationsNative.ResourceContextOperationsNative.
Module CMP := ResourceComparisonOperations.ResourceComparisonOperations.
Module T := ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.
Module E := ResourceExpressionValidity.ResourceExpressionValidity.
Module GT := GuardedTables.GuardedTables.
Module NT := NamedTemplates.NamedTemplates.
Definition C := BC.C.
Definition Atom t := NClosed(BC.atom t).
Definition Unary t x := BC.Node(Atom t)x.
Definition Binary t x y := BC.Node(Atom t)(BC.Node x y).
Definition Sort r := Unary TSort r.
Definition VariableNode i := Unary TVar i.
Definition Lambda a b := Binary TLam a b.
Definition Apply f u := Binary TApp f u.
Definition RVar a := Unary CVar a.
Definition RAbs d := Unary CAbstraction d.
Definition RApp f ds := Binary CApplication f ds.
Definition ArrowT As B := Binary TPi As B.
Definition RC := Atom CSort.
Definition Ground := Atom NZero.
Definition indices := [(1,C);(2,C);(3,C);(4,C);(5,E.E)].
Definition predicate := npis indices(NSort 4).
Definition At p m d g a e := napps p[m;d;g;a;e].
Inductive rule := constant | variable | abstraction | application | nil | cons.
Definition is_args r := match r with nil|cons=>true|_=>false end.
Definition method r := match r with constant=>22|variable=>23|abstraction=>24
  |application=>25|nil=>26|cons=>27 end.
Definition args_from trace p q r := match r with
 |constant=>[(40,C);(41,CMP.Zip(NVar 40)(NVar 0));(42,GT.B);
   (43,O.Num(NVar 40));(44,napps trace[NVar 40;NVar 0;NVar 41;NVar 42])]
 |variable=>[(40,C);(41,C);(42,O.Num(NVar 40));(43,BC.G(NVar 41))]
 |abstraction=>[(40,C);(41,C);(42,C);(43,C);(44,C);(45,E.E);(46,C);(47,C);
   (48,BC.G(NVar 40));(49,At p(NVar 41)(NVar 42)(NVar 43)(NVar 44)(NVar 45));
   (50,O.Bnd(NVar 43)(NVar 46));(51,O.Out(NVar 43)(NVar 47))]
 |application=>[(40,C);(41,C);(42,C);(43,C);(44,C);(45,C);(46,E.E);
   (47,C);(48,C);(49,E.E);(50,C);
   (51,At p(NVar 40)(NVar 42)(NVar 43)(ArrowT(NVar 44)(NVar 45))(NVar 46));
   (52,At q(NVar 41)(NVar 44)(NVar 47)(NVar 48)(NVar 49));
   (53,O.App(NVar 43)(NVar 48)(NVar 50))]
 |nil=>[(40,C);(41,BC.G(NVar 40))]
 |cons=>[(40,C);(41,C);(42,C);(43,C);(44,C);(45,C);(46,C);(47,E.E);
   (48,C);(49,E.E);(50,C);(51,CMP.Zip(NVar 46)(NVar 41));(52,GT.B);
   (53,At p(NVar 40)(NVar 43)(NVar 45)(NVar 46)(NVar 47));
   (54,At q(NVar 40)(NVar 42)(NVar 44)(NVar 48)(NVar 49));
   (55,napps trace[NVar 46;NVar 41;NVar 51;NVar 52]);
   (56,O.App(NVar 45)(NVar 48)(NVar 50))]
 end.
Definition args := args_from(NClosed CMP.trace).
Definition result_indices r := match r with
 |constant=>[Sort(NVar 40);RC;O.Nil;Ground;E.Leaf(NVar 42)]
 |variable=>[VariableNode(NVar 40);RVar(NVar 41);O.Cons(NVar 40)(NVar 41)O.Nil;
   NVar 41;E.Leaf(T.Check true(NVar 41))]
 |abstraction=>[Lambda(NVar 40)(NVar 41);RAbs(NVar 42);NVar 47;
   ArrowT(NVar 46)(NVar 44);NVar 45]
 |application=>[Apply(NVar 40)(NVar 41);RApp(NVar 42)(NVar 47);NVar 50;
   NVar 45;E.Both(NVar 46)(NVar 49)]
 |nil=>[NVar 40;O.Nil;O.Nil;O.Nil;E.True]
 |cons=>[NVar 40;O.TypeCons(NVar 41)(NVar 42);O.TypeCons(NVar 43)(NVar 44);
   NVar 50;E.Both(E.Both(NVar 47)(E.Leaf(NVar 52)))(NVar 49)]
 end.
Definition conclusion p q r := napps(if is_args r then q else p)(result_indices r).
Definition rules := [constant;variable;abstraction;application;nil;cons].
Definition fields_from trace := [(20,predicate);(21,predicate)]++
 map(fun r=>(method r,npis(args_from trace(NVar 20)(NVar 21)r)(conclusion(NVar 20)(NVar 21)r)))rules.
Definition fields := fields_from(NClosed CMP.trace).
Definition graph_type := close(npis([(0,C)]++indices)(NSort 12))eq_refl.
Definition graph_template (arguments:bool) trace := nlams([(0,C)]++indices)
 (npis(fields_from trace)(napps(NVar(if arguments then 21 else 20))(map NVar[1;2;3;4;5]))).
Definition graph (arguments:bool) := close(graph_template arguments(NClosed CMP.trace))
 (ltac:(destruct arguments;reflexivity)).
Definition family arguments := NApp(NClosed(graph arguments))(NVar 0).
Definition Analysis s m d g a e := napps(NClosed(graph false))[s;m;d;g;a;e].
Definition ArgumentGraph s u As ds g e := napps(NClosed(graph true))[s;u;As;ds;g;e].
Definition use h := napps h(map NVar[20;21;22;23;24;25;26;27]).
Definition recursive r i := match r,i with
 |abstraction,49|application,51|application,52|cons,53|cons,54=>true|_,_=>false end.
Definition constructor_type r := close(npis([(0,C)]++args(family false)(family true)r)
 (conclusion(family false)(family true)r))(ltac:(destruct r;reflexivity)).
Definition constructor r := close(nlams([(0,C)]++args(family false)(family true)r++fields)
 (napps(NVar(method r))(map(fun it=>let i:=fst it in
   if recursive r i then use(NVar i)else NVar i)(args(family false)(family true)r))))
 (ltac:(destruct r;reflexivity)).
Definition constructor_rank r := match r with constant|variable|nil=>12|_=>13 end.
Theorem graph_type_sorted : Typed ε graph_type(𝓤 4).
Proof. RkCheck.certify_with 512. Qed.
(** The checked open template treats the already proved comparison family as
    a variable. ORIGINAL substitution then installs its actual closed program. *)
Definition open_graph arguments : Term nat 1 :=
 match assemble(graph_template arguments(NVar 90))[90] with Some t=>t |None=>𝓤 0 end.
Lemma open_graph_typed arguments : Typed(ε & CMP.trace_type)(open_graph arguments)(lift_closed graph_type).
Proof. destruct arguments;RkCheck.certify_with 4096. Qed.
Theorem graph_sorted arguments : Typed ε(graph arguments)graph_type.
Proof.
 pose proof(Typing.substitution_lemma RankSorts CMP.trace CMP.trace_type
   (open_graph arguments)(lift_closed graph_type)(open_graph_typed arguments)CMP.trace_sorted)as H.
 rewrite subst_closed,lift_closed_zero in H.
 assert(E:NT.evaluate(graph_template arguments(NVar 90))(NT.singleton 90 CMP.trace)=
   Some(subst(open_graph arguments)CMP.trace)).
 { apply NT.evaluate_subst;destruct arguments;reflexivity. }
 assert(F:NT.evaluate(graph_template arguments(NVar 90))(NT.singleton 90 CMP.trace)=Some(graph arguments)).
 { rewrite (NT.evaluate_ext _ _ (NT.singleton 90 CMP.trace)
     (NT.update(NT.names [])90(lift_closed CMP.trace))).
   - rewrite <- NT.evaluate_substitute_named.
     destruct arguments;apply NT.close_evaluate.
   - intro x;unfold NT.singleton,NT.update,NT.names.
     rewrite lift_closed_zero;destruct(Nat.eqb x 90);reflexivity. }
 rewrite F in E;injection E as E;now rewrite E.
Qed.
End ResourceAnalysisNative.
Print Assumptions ResourceAnalysisNative.graph_sorted.
