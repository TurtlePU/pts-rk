(** Joint certificate traversal and independent resource-analysis transformation.
    The fixed parameters are the selected sort s and the unlifted replacement u.
    Literal indices retain current replacement, both annotated sources, proofs,
    stream/log/suffix, contexts, common classifier and residual programs.
    [needs] records only residuals of the independently supplied replacement
    analyses. No endpoint Analysis, output generation or Valid is assumed.
    The selected base Analysis concerns the independent INPUT u; a genuine
    zero-cutoff lift chain constructs its current-depth target.

    The motive is U5: a validity consumer can carry all three canonicality
    witnesses together with its forward low-validity map. Chain fibres U16
    force methods U17 and graph fibres U18. Recursive constructors have full
    type rank19; the same Valid predicate remains U1. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceAnalysisLiftChain
  ResourceSourceSubstitution ResourceSubstitutionLists NamedInstantiation
  SortedLambdaCheck NamedBeta.
Import ListNotations.
Module ResourceSubstitutionWalk.
Import CommonCodes Core Structural.
Module N := ResourceAnalysisNative.ResourceAnalysisNative.
Module E := ResourceExpressionValidity.ResourceExpressionValidity.
Module BC := BranchingCarrier.BranchingCarrier.
Module O := ResourceContextOperationsNative.ResourceContextOperationsNative.
Module CMP := ResourceComparisonOperations.ResourceComparisonOperations.
Module GT := GuardedTables.GuardedTables.
Module T := ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.
Module B := ResourceSourceLiftBinary.ResourceSourceLiftBinary.
Module IX := ResourceSourceLiftIndex.ResourceSourceLiftIndex.
Module SS := ResourceSourceSubstitution.ResourceSourceSubstitution.
Module SL := ResourceSourceLift.ResourceSourceLift.
Module LC := ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.
Module LS := ResourceSubstitutionLists.ResourceSubstitutionLists.
Module NT := NamedTemplates.NamedTemplates.
Definition C := BC.C.
Definition Unit4 := nArrow C C.
Definition star4 := NLam 300 C(NVar 300).
Definition globals := [(0,C);(1,C)].
Definition indices := [(2,C);(3,C);(4,C);(5,C);(6,C);(7,C);(8,C);
 (9,C);(10,C);(11,C);(12,C);(13,C);(14,E.E);(15,E.E);(16,E.E)].
Definition predicate := npis indices(NSort 5).
Definition At p k v m m' d stream out used rest g g' a e e' needs :=
 napps p[k;v;m;m';d;stream;out;used;rest;g;g';a;e;e';needs].
Inductive rule := constant | selected | other | abstraction | application | nil | cons.
Definition rules := [constant;selected;other;abstraction;application;nil;cons].
Definition is_args r := match r with nil|cons=>true|_=>false end.
Definition method r := match r with constant=>22|selected=>23|other=>24
 |abstraction=>25|application=>26|nil=>27|cons=>28 end.
Definition args_from chain analysis trace substitution lifting p q r := match r with
|constant=>[(40,C);(41,C);(42,C);(43,C);
 (44,CMP.Zip(NVar 42)(NVar 0));(45,GT.B);(46,B.Num(NVar 42));
 (47,napps trace[NVar 42;NVar 0;NVar 44;NVar 45]);(48,BC.G(NVar 43))]
|selected=>[(40,C);(41,C);(42,C);(43,C);(44,C);(45,C);(46,C);(47,E.E);
 (48,B.Num(NVar 40));(49,BC.G(NVar 42));(50,BC.G(NVar 43));(51,BC.G(NVar 44));
 (52,napps analysis[NVar 0;NVar 1;NVar 43;NVar 45;NVar 42;NVar 47]);
 (53,napps chain[NVar 0;NVar 40;NVar 1;NVar 41;NVar 43;NVar 45;NVar 46;NVar 42;NVar 47])]
|other=>[(40,C);(41,C);(42,C);(43,C);(44,C);(45,C);
 (46,IX.Lift(NVar 40)(NVar 43)(NVar 42));(47,BC.G(NVar 44));(48,BC.G(NVar 45))]
|abstraction=>[(40,C);(41,C);(42,C);(43,C);(44,C);(45,C);(46,C);(47,C);
 (48,C);(49,C);(50,C);(51,C);(52,C);(53,C);(54,C);(55,C);
 (56,E.E);(57,E.E);(58,E.E);(59,C);(60,C);(61,C);
 (62,B.Succ(NVar 40)(NVar 41));(63,napps lifting[B.Zero;NVar 42;NVar 43]);
 (64,napps substitution[NVar 40;NVar 42;NVar 44;NVar 45]);
 (65,At p(NVar 41)(NVar 43)(NVar 46)(NVar 47)(NVar 48)(NVar 50)
   (NVar 49)(NVar 51)(NVar 52)(NVar 53)(NVar 54)(NVar 55)(NVar 56)(NVar 57)(NVar 58));
 (66,O.Bnd(NVar 53)(NVar 59));(67,O.Bnd(NVar 54)(NVar 59));
 (68,O.Out(NVar 53)(NVar 60));(69,O.Out(NVar 54)(NVar 61))]
|application=>[(40,C);(41,C);(42,C);(43,C);(44,C);(45,C);(46,C);(47,C);
 (48,C);(49,C);(50,C);(51,C);(52,C);(53,C);(54,C);(55,C);(56,C);(57,C);
 (58,C);(59,C);(60,E.E);(61,E.E);(62,E.E);(63,C);(64,C);
 (65,E.E);(66,E.E);(67,E.E);(68,C);(69,C);
 (70,At p(NVar 40)(NVar 41)(NVar 42)(NVar 43)(NVar 46)(NVar 50)
   (NVar 47)(NVar 51)(NVar 52)(NVar 56)(NVar 57)(N.ArrowT(NVar 58)(NVar 59))
   (NVar 60)(NVar 61)(NVar 62));
 (71,At q(NVar 40)(NVar 41)(NVar 44)(NVar 45)(NVar 48)(NVar 52)
   (NVar 49)(NVar 53)(NVar 54)(NVar 63)(NVar 64)(NVar 58)(NVar 65)(NVar 66)(NVar 67));
 (72,O.App(NVar 56)(NVar 63)(NVar 68));(73,O.App(NVar 57)(NVar 64)(NVar 69));
 (74,LS.App(NVar 51)(NVar 53)(NVar 55))]
|nil=>[(40,C);(41,C);(42,C);(43,C);(44,C);
 (45,napps substitution[NVar 40;NVar 41;NVar 42;NVar 43]);(46,BC.G(NVar 44))]
|cons=>[(40,C);(41,C);(42,C);(43,C);(44,C);(45,C);(46,C);(47,C);
 (48,C);(49,C);(50,C);(51,C);(52,C);(53,C);(54,C);(55,C);(56,C);(57,C);
 (58,C);(59,E.E);(60,E.E);(61,E.E);(62,C);(63,C);(64,E.E);(65,E.E);
 (66,E.E);(67,C);(68,C);(69,CMP.Zip(NVar 58)(NVar 44));(70,GT.B);
 (71,At p(NVar 40)(NVar 41)(NVar 42)(NVar 43)(NVar 46)(NVar 50)
   (NVar 47)(NVar 51)(NVar 52)(NVar 56)(NVar 57)(NVar 58)(NVar 59)(NVar 60)(NVar 61));
 (72,At q(NVar 40)(NVar 41)(NVar 42)(NVar 43)(NVar 48)(NVar 52)
   (NVar 49)(NVar 53)(NVar 54)(NVar 62)(NVar 63)(NVar 45)(NVar 64)(NVar 65)(NVar 66));
 (73,napps trace[NVar 58;NVar 44;NVar 69;NVar 70]);
 (74,O.App(NVar 56)(NVar 62)(NVar 67));(75,O.App(NVar 57)(NVar 63)(NVar 68));
 (76,LS.App(NVar 51)(NVar 53)(NVar 55))]
end.
Definition args := args_from(NClosed LC.family)(NClosed(N.graph false))
 (NClosed CMP.trace)(NClosed SS.substitution)(NClosed SL.lifting).
Definition result_indices r := match r with
|constant=>[NVar 40;NVar 41;N.Sort(NVar 42);N.Sort(NVar 42);N.RC;NVar 43;N.RC;
 LS.Nil;NVar 43;O.Nil;O.Nil;N.Ground;E.Leaf(NVar 45);E.Leaf(NVar 45);E.True]
|selected=>[NVar 40;NVar 41;N.VariableNode(NVar 40);NVar 41;N.RVar(NVar 42);
 LS.Cons(NVar 43)(NVar 44);NVar 43;LS.Cons(BC.Node(NVar 42)(NVar 43))LS.Nil;
 NVar 44;O.Cons(NVar 40)(NVar 42)O.Nil;NVar 46;NVar 42;
 E.Leaf(T.Check true(NVar 42));NVar 47;NVar 47]
|other=>[NVar 40;NVar 41;N.VariableNode(NVar 42);N.VariableNode(NVar 43);
 N.RVar(NVar 44);NVar 45;N.RVar(NVar 44);LS.Nil;NVar 45;
 O.Cons(NVar 42)(NVar 44)O.Nil;O.Cons(NVar 43)(NVar 44)O.Nil;NVar 44;
 E.Leaf(T.Check true(NVar 44));E.Leaf(T.Check true(NVar 44));E.True]
|abstraction=>[NVar 40;NVar 42;N.Lambda(NVar 44)(NVar 46);N.Lambda(NVar 45)(NVar 47);
 N.RAbs(NVar 48);NVar 50;N.RAbs(NVar 49);NVar 51;NVar 52;NVar 60;NVar 61;
 N.ArrowT(NVar 59)(NVar 55);NVar 56;NVar 57;NVar 58]
|application=>[NVar 40;NVar 41;N.Apply(NVar 42)(NVar 44);N.Apply(NVar 43)(NVar 45);
 N.RApp(NVar 46)(NVar 48);NVar 50;N.RApp(NVar 47)(NVar 49);NVar 55;NVar 54;
 NVar 68;NVar 69;NVar 59;E.Both(NVar 60)(NVar 65);E.Both(NVar 61)(NVar 66);
 E.Both(NVar 62)(NVar 67)]
|nil=>[NVar 40;NVar 41;NVar 42;NVar 43;LS.Nil;NVar 44;LS.Nil;LS.Nil;NVar 44;
 O.Nil;O.Nil;O.Nil;E.True;E.True;E.True]
|cons=>[NVar 40;NVar 41;NVar 42;NVar 43;LS.Cons(NVar 46)(NVar 48);NVar 50;
 LS.Cons(NVar 47)(NVar 49);NVar 55;NVar 54;NVar 67;NVar 68;
 O.TypeCons(NVar 44)(NVar 45);
 E.Both(E.Both(NVar 59)(E.Leaf(NVar 70)))(NVar 64);
 E.Both(E.Both(NVar 60)(E.Leaf(NVar 70)))(NVar 65);E.Both(NVar 61)(NVar 66)]
end.
Definition conclusion p q r := napps(if is_args r then q else p)(result_indices r).
Definition fields_from chain analysis trace substitution lifting :=
 [(20,predicate);(21,predicate)]++map(fun r=>(method r,
 npis(args_from chain analysis trace substitution lifting(NVar 20)(NVar 21)r)
 (conclusion(NVar 20)(NVar 21)r)))rules.
Definition fields := fields_from(NClosed LC.family)(NClosed(N.graph false))
 (NClosed CMP.trace)(NClosed SS.substitution)(NClosed SL.lifting).
Definition graph_type := close(npis(globals++indices)(NSort 18))eq_refl.
Definition graph_template (arguments:bool) chain analysis trace substitution lifting :=
 nlams(globals++indices)(npis(fields_from chain analysis trace substitution lifting)
 (napps(NVar(if arguments then 21 else 20))(map NVar[2;3;4;5;6;7;8;9;10;11;12;13;14;15;16]))).
Definition graph (arguments:bool) := close(graph_template arguments(NClosed LC.family)
 (NClosed(N.graph false))(NClosed CMP.trace)(NClosed SS.substitution)(NClosed SL.lifting))
 (ltac:(destruct arguments;reflexivity)).
Definition family arguments := napps(NClosed(graph arguments))[NVar 0;NVar 1].
Definition Walk s u k v m m' d stream out used rest g g' a e e' needs :=
 napps(NClosed(graph false))[s;u;k;v;m;m';d;stream;out;used;rest;g;g';a;e;e';needs].
Definition Arguments s u k v m m' d stream out used rest g g' a e e' needs :=
 napps(NClosed(graph true))[s;u;k;v;m;m';d;stream;out;used;rest;g;g';a;e;e';needs].
Definition use h := napps h(map NVar[20;21;22;23;24;25;26;27;28]).
Definition recursive r i := match r,i with
 |abstraction,65|application,70|application,71|cons,71|cons,72=>true|_,_=>false end.
Definition constructor_type r := close(npis(globals++args(family false)(family true)r)
 (conclusion(family false)(family true)r))(ltac:(destruct r;reflexivity)).
Definition constructor r := close(nlams(globals++args(family false)(family true)r++fields)
 (napps(NVar(method r))(map(fun field=>let i:=fst field in
 if recursive r i then use(NVar i)else NVar i)(args(family false)(family true)r))))
 (ltac:(destruct r;reflexivity)).
Definition constructor_rank r := match r with abstraction|application|cons=>19|_=>18 end.

Definition lifting_type := Arrow BC.carrier(Arrow BC.carrier(Arrow BC.carrier(𝓤 12))).
Definition open_names := [94;93;92;91;90].
Definition open_context := ε & LC.family_type & lift_closed N.graph_type &
 lift_closed CMP.trace_type & lift_closed SS.substitution_type & lift_closed lifting_type.
Definition abstract_graph arguments := graph_template arguments
 (NVar 90)(NVar 91)(NVar 92)(NVar 93)(NVar 94).
Definition open_graph arguments : Term nat 5 :=
 match assemble(abstract_graph arguments)open_names with Some t=>t|None=>𝓤 0 end.
Theorem graph_type_sorted : Typed ε graph_type(𝓤 4).
Proof. RkCheck.certify_with 1024. Qed.
Lemma open_graph_typed arguments : Typed open_context(open_graph arguments)(lift_closed graph_type).
Proof. destruct arguments;RkCheck.certify_with 8192. Qed.
Definition filling : Fin 5->closed_term :=
 fin_match SL.lifting(fin_match SS.substitution(fin_match CMP.trace
 (fin_match(N.graph false)(fin_match LC.family(fun i:Fin 0=>match i with end))))).
Lemma filling_typed : TypedSub open_context ε filling.
Proof.
 intro i;dependent elimination i as[fzero|fsucc i].
 - change(Typed ε SL.lifting(replace filling(lift_closed lifting_type))).
   rewrite replace_lift_closed,lift_closed_zero;exact SL.lifting_sorted.
 - dependent elimination i as[fzero|fsucc i].
   + change(Typed ε SS.substitution(replace filling(lift_closed SS.substitution_type))).
     rewrite replace_lift_closed,lift_closed_zero;exact SS.substitution_sorted.
   + dependent elimination i as[fzero|fsucc i].
     * change(Typed ε CMP.trace(replace filling(lift_closed CMP.trace_type))).
       rewrite replace_lift_closed,lift_closed_zero;exact CMP.trace_sorted.
     * dependent elimination i as[fzero|fsucc i].
       -- change(Typed ε(N.graph false)(replace filling(lift_closed N.graph_type))).
          rewrite replace_lift_closed,lift_closed_zero;exact(N.graph_sorted false).
       -- dependent elimination i as[fzero|fsucc i];[|dependent elimination i].
          change(Typed ε LC.family(replace filling(lift_closed LC.family_type))).
          rewrite replace_lift_closed,lift_closed_zero;exact LC.family_sorted.
Qed.
Definition filled_environment := NT.update(NT.update(NT.update(NT.update(NT.update
 (NT.names [])90 LC.family)91(N.graph false))92 CMP.trace)93 SS.substitution)94 SL.lifting.
Lemma filling_environment x : filled_environment x=
 option_map(replace filling)(NT.names open_names x).
Proof.
 unfold filled_environment,NT.update,NT.names,open_names;cbn[lookup].
 destruct(PeanoNat.Nat.eqb x 94);[reflexivity|].
 destruct(PeanoNat.Nat.eqb x 93);[reflexivity|].
 destruct(PeanoNat.Nat.eqb x 92);[reflexivity|].
 destruct(PeanoNat.Nat.eqb x 91);[reflexivity|].
 destruct(PeanoNat.Nat.eqb x 90);reflexivity.
Qed.
Lemma evaluate_update_closed t x c(e:NT.environment 0) :
 NT.evaluate t(NT.update e x c)=NT.evaluate(NT.substitute_named x c t)e.
Proof. rewrite NT.evaluate_substitute_named,lift_closed_zero;reflexivity. Qed.
Lemma filled_graph arguments : NT.evaluate(abstract_graph arguments)filled_environment=Some(graph arguments).
Proof.
 destruct arguments;unfold filled_environment;rewrite !evaluate_update_closed;
 apply NT.close_evaluate.
Qed.
Lemma fill_graph arguments : replace filling(open_graph arguments)=graph arguments.
Proof.
 assert(A:NT.evaluate(abstract_graph arguments)(NT.names open_names)=Some(open_graph arguments))
 by(destruct arguments;reflexivity).
 pose proof(NT.evaluate_replace(abstract_graph arguments) _ _ filling
 (NT.names open_names)filled_environment filling_environment)as H.
 exact(f_equal(fun t=>match t with Some t=>t|None=>𝓤 0 end)
 (eq_trans(eq_sym(f_equal(option_map(replace filling))A))
 (eq_trans(eq_sym H)(filled_graph arguments)))).
Qed.
Theorem graph_sorted arguments : Typed ε(graph arguments)graph_type.
Proof.
 pose proof(typing_replace _ _ _(open_graph_typed arguments)_ ε filling filling_typed)as H.
 rewrite fill_graph,replace_lift_closed,lift_closed_zero in H;exact H.
Qed.
Lemma graph_inline arguments n(e:NT.environment n) :
 NT.evaluate(graph_template arguments(NClosed LC.family)(NClosed(N.graph false))
 (NClosed CMP.trace)(NClosed SS.substitution)(NClosed SL.lifting))e=
 NT.evaluate(NClosed(graph arguments))e.
Proof. destruct arguments;apply NT.evaluate_close. Qed.
End ResourceSubstitutionWalk.
Print Assumptions ResourceSubstitutionWalk.graph_type_sorted.
Print Assumptions ResourceSubstitutionWalk.graph_sorted.
