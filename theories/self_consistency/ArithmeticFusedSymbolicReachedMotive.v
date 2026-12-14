(** Only contexts and sites reachable from a specified root call need the
    subject-typing conclusion. The same bounded induction formula applies
    to every physical source and every independently paid target. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticSourceModelWitnesses
 ArithmeticFusedSymbolicLambdaMotive ArithmeticFusedSymbolicPlateauPredicate ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicSiteGraph ArithmeticFusedSymbolicSiteBounds
 ArithmeticFusedSymbolicSiteStep ArithmeticFusedSymbolicSite ArithmeticParallelPassObservation ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticGroundHornSyntax ArithmeticDiscreteOrder ArithmeticClauseFormula.
Module ArithmeticFusedSymbolicReachedMotive.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation sub:=ArithmeticParallelPassObservation.sub.
Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path. Local Abbreviation base:=ArithmeticFusedSymbolicLambdaMotive.point.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation value:=ArithmeticFusedSymbolicPlateauPredicate.value.
Definition point Q p q root W T s D C:=Imp (path Q p q root s D)(base (normal_bound Q)W T s D C).
Definition test Q p q root W T s:=ArithmeticBoundedQuantifierBlocks.alls 2 W (point (up_parameters 2 Q)(ren (fun i=>2+i)p)(ren (fun i=>2+i)q)
 (up 2 root)(up 2 W)(up 2 T)(ren (fun i=>2+i)s)(Var 1)(Var 0)).
Definition result Q Z p q root s:=test Q p q root (normal_bound Z)(normal_table Z)s.
Definition obs (a b:term) (i:nat):=match i with 0=>a|_=>b end.
Definition template:=test (HereditaryNormalParameters (Var 17)(Var 18)(Var 19)(Var 20)(Var 21)(Var 22)(Var 23)(Var 24))
 (obs (Var 25)(Var 26))(obs (Var 27)(Var 28))(Var 29)(Var 30)(Var 31)Var.
Definition env Q Z (p q:nat->term) root (i:nat):=nth i [syntax_bound Q;normal_bound Q;worker_bound Q;entry_bound Q;syntax_table Q;normal_table Q;worker_table Q;
 entry_table Q;p 0;p 5;q 0;q 5;root;normal_bound Z;normal_table Z] Zero.
Lemma point_ren Q p q root W T s D C f:rename_formula f (point Q p q root W T s D C)=point (rename_parameters f Q)(ren f p)(ren f q)(rn f root)(rn f W)(rn f T)(ren f s)(rn f D)(rn f C).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticFusedSymbolicSiteGraph.path_ren,ArithmeticFusedSymbolicLambdaMotive.point_ren;reflexivity. Qed.
Lemma point_sub Q p q root W T s D C f:subst_formula f (point Q p q root W T s D C)=point (subst_parameters f Q)(sub f p)(sub f q)(subst_term f root)(subst_term f W)(subst_term f T)(sub f s)(subst_term f D)(subst_term f C).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticFusedSymbolicSiteGraph.path_sub,ArithmeticFusedSymbolicLambdaMotive.point_sub;reflexivity. Qed.
Local Ltac expose:=unfold point,path,ArithmeticFusedSymbolicSiteGraph.ceiling,ArithmeticFusedSymbolicSiteGraph.guard,ArithmeticFusedSymbolicSiteGraph.closed,
 ArithmeticFusedSymbolicSiteGraph.rule,ArithmeticFusedSymbolicSiteGraph.bound,ArithmeticFusedSymbolicSiteBounds.limit,ArithmeticFusedSymbolicSiteBounds.charges,ArithmeticFusedSymbolicSiteStep.point,
 ArithmeticFusedSymbolicSiteStep.link,ArithmeticFusedSymbolicSite.state,ArithmeticFusedSymbolicSite.receipt,ArithmeticFusedSymbolicSiteGraph.vertex,base,ren,sub.
Lemma test_ren Q p q root W T s f:rename_formula f (test Q p q root W T s)=test (rename_parameters f Q)(ren f p)(ren f q)(rn f root)(rn f W)(rn f T)(ren f s).
Proof. unfold test;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;expose;
 change (rename_term (fun i=>2+i) ?t) with (up 2 t);repeat rewrite ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma test_sub Q p q root W T s f:subst_formula f (test Q p q root W T s)=test (subst_parameters f Q)(sub f p)(sub f q)(subst_term f root)(subst_term f W)(subst_term f T)(sub f s).
Proof. unfold test;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;expose;
 change (rename_term (fun i=>2+i) ?t) with (up 2 t);repeat rewrite ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma moved Q Z p q root s f:rename_formula f (result Q Z p q root s)=result (rename_parameters f Q)(rename_parameters f Z)(ren f p)(ren f q)(rn f root)(ren f s).
Proof. apply test_ren. Qed.
Lemma template_bounded:bounded template.
Proof. unfold template,test,point,base,win,ArithmeticPairEnvelope.ArithmeticPairEnvelope.envelope;apply ArithmeticBoundedQuantifierBlocks.alls_bounded;
 repeat first [apply ArithmeticFusedSymbolicSiteGraph.bounded_path|apply fact_bounded|apply bounded_imp|constructor]. Qed.
Lemma evaluate Q Z p q root s:value template (env Q Z p q root)s=result Q Z p q root s.
Proof. unfold template,value;rewrite test_sub;destruct Q;reflexivity. Qed.
Lemma moved_evaluate Q Z p q root s f:value template (ren f(env Q Z p q root))s=result (rename_parameters f Q)(rename_parameters f Z)(ren f p)(ren f q)(rn f root)s.
Proof. rewrite <-evaluate;apply ArithmeticFusedSymbolicPlateauPredicate.value_ext;[intro i;unfold env,ren;destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]];try reflexivity;destruct i;reflexivity|reflexivity]. Qed.
Definition use G Q Z p q root (s:nat->term) D C (v:derives G (result Q Z p q root s))(hit:derives G (path Q p q root s D))(w:derives G (win (normal_bound Q)(s 1)D))
 (nz:derives G (nf Z (s 0)(s 11)))(tz:derives G (ty Z (s 0)D(s 11)C)):derives G (ty Z (s 0)D(s 8)(s 11)).
Proof.
 pose (a:=fun i=>nth i [C;D] Zero). pose (cap:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [s 0;D;s 11;C] i tz)).
 assert (fit:forall i,i<2->derives G (Le (a i)(normal_bound Z))) by (intros [|[|j]] h;try lia;[exact (cap 3)|exact (cap 1)]).
 pose proof (ArithmeticUniversalBlocks.assigned 2 G (normal_bound Z) _ a fit v) as h;rewrite point_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up in h.
 unfold point,path,ArithmeticFusedSymbolicSiteGraph.ceiling,ArithmeticFusedSymbolicSiteGraph.guard,ArithmeticFusedSymbolicSiteGraph.closed,
 ArithmeticFusedSymbolicSiteGraph.rule,ArithmeticFusedSymbolicSiteGraph.bound,ArithmeticFusedSymbolicSiteBounds.limit,ArithmeticFusedSymbolicSiteBounds.charges,ArithmeticFusedSymbolicSiteStep.point,
 ArithmeticFusedSymbolicSiteStep.link,ArithmeticFusedSymbolicSite.state,ArithmeticFusedSymbolicSite.receipt,ArithmeticFusedSymbolicSiteGraph.vertex,base,ren,sub in h.
 change (rename_term (fun i=>2+i) ?t) with (up 2 t) in h;repeat rewrite ArithmeticLocalAssignments.assign_up in h.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ h hit) w) nz) tz).
Qed.
Definition intro G Q Z p q root (s:nat->term) (go:forall J f D C,mv G J f->
 derives J (path (rename_parameters f Q)(ren f p)(ren f q)(rn f root)(ren f s)D)->derives J (win (rn f(normal_bound Q))(rn f(s 1))D)->
 derives J (nf (rename_parameters f Z)(rn f(s 0))(rn f(s 11)))->derives J (ty (rename_parameters f Z)(rn f(s 0))D(rn f(s 11))C)->
 derives J (ty (rename_parameters f Z)(rn f(s 0))D(rn f(s 8))(rn f(s 11)))):derives G (result Q Z p q root s).
Proof. unfold result,test;apply ArithmeticBoundedQuantifierBlocks.introduce;do 4 apply imp_intro;set (f:=fun j=>2+j).
 match goal with |-derives ?J _=>assert (m:mv G J f) by (intros F d;do 4 apply under;apply ArithmeticBoundedQuantifierBlocks.push;exact d) end.
 apply (go _ f (Var 1)(Var 0)m);[do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here]. Qed.
End ArithmeticFusedSymbolicReachedMotive.
Print Assumptions ArithmeticFusedSymbolicReachedMotive.use.
