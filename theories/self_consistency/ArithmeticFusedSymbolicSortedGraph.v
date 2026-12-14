(** A finite set is closed when it contains both actual projections of every
    product already in it. Its vertices use just the 13 sorted-site fields.
    The source and target carriers stay fixed throughout a product subtree. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticFusedSymbolicSortedSite ArithmeticFusedSymbolicSortedEdge ArithmeticFusedPathClosure ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticClauseFormula ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticFiniteSetActions ArithmeticFiniteComprehension ArithmeticParallelPassObservation
 ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticTermTowerBounds ArithmeticNormalHistorySyntax.
Module ArithmeticFusedSymbolicSortedGraph.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation sub:=ArithmeticParallelPassObservation.sub.
Local Abbreviation bound:=ArithmeticFusedSymbolicSortedSite.bound. Local Abbreviation state:=ArithmeticFusedSymbolicSortedSite.state.
Local Abbreviation link:=ArithmeticFusedSymbolicSortedEdge.link. Local Abbreviation member:=ArithmeticFiniteComprehension.member.
Definition vertex (s:nat->term):=tuple_term [s 0;s 1;s 2;s 3;s 4;s 5;s 6;s 7;s 8;s 9;s 10;s 11;s 12].
Definition ceiling Q Z p:=ArithmeticTermTowerBounds.iterate (36*13)(bound Q Z p).
Definition rule c Q Z p table old new s v:=Imp (state Q Z p s)(Imp (state Q Z p v)(Imp (link c Q s v old new)
 (Imp (member table (vertex s))(member table (vertex v))))).
Definition one c Q Z p table:=ArithmeticBoundedQuantifierBlocks.alls 28 (bound Q Z p)(rule c (up_parameters 28 Q)(up_parameters 28 Z)(ren (fun i=>28+i)p)
 (up 28 table)(Var 0)(Var 1)(fun i=>Var(2+i))(fun i=>Var(15+i))).
Definition closed Q Z p table:=And (one false Q Z p table)(one true Q Z p table).
Definition guard Q Z p:=closed (rename_parameters S Q)(rename_parameters S Z)(ren S p)(Var 0).
Definition path Q Z p root s:=ArithmeticFusedPathClosure.path (ceiling Q Z p)(guard Q Z p)root (vertex s).
Lemma bound_sub Q Z p f:subst_term f (bound Q Z p)=bound (subst_parameters f Q)(subst_parameters f Z)(sub f p).
Proof. unfold bound,ArithmeticFusedSymbolicSortedSite.charges;rewrite ArithmeticCallSyntax.invoke_subst;cbn [map];rewrite ArithmeticNormalHistorySyntax.storage_subst;reflexivity. Qed.
Lemma vertex_ren s f:rn f (vertex s)=vertex (ren f s).
Proof. unfold vertex;rewrite ArithmeticCallSyntax.tuple_rename;reflexivity. Qed.
Lemma vertex_sub s f:subst_term f (vertex s)=vertex (sub f s).
Proof. unfold vertex;rewrite ArithmeticCallSyntax.tuple_subst;reflexivity. Qed.
Lemma rule_ren c Q Z p table a b s v f:rename_formula f (rule c Q Z p table a b s v)=rule c (rename_parameters f Q)(rename_parameters f Z)(ren f p)(rn f table)(rn f a)(rn f b)(ren f s)(ren f v).
Proof. unfold rule;cbn [rename_formula];rewrite !ArithmeticFusedSymbolicSortedSite.state_ren,ArithmeticFusedSymbolicSortedEdge.link_ren,!ArithmeticFiniteSetActions.member_rename,!vertex_ren;reflexivity. Qed.
Lemma rule_sub c Q Z p table a b s v f:subst_formula f (rule c Q Z p table a b s v)=rule c (subst_parameters f Q)(subst_parameters f Z)(sub f p)(subst_term f table)(subst_term f a)(subst_term f b)(sub f s)(sub f v).
Proof. unfold rule;cbn [subst_formula];rewrite !ArithmeticFusedSymbolicSortedSite.state_sub,ArithmeticFusedSymbolicSortedEdge.link_sub,!ArithmeticFiniteSetActions.member_subst,!vertex_sub;reflexivity. Qed.
Local Ltac expose:=unfold rule,link,state,ArithmeticFusedSymbolicSite.ArithmeticFusedSymbolicSite.receipt,vertex,ren,sub.
Lemma one_ren c Q Z p table f:rename_formula f (one c Q Z p table)=one c (rename_parameters f Q)(rename_parameters f Z)(ren f p)(rn f table).
Proof. unfold one;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,ArithmeticFusedSymbolicSortedSite.bound_ren,rule_ren,!up_parameters_rename,ArithmeticBoundedClauseSyntax.up_rename;
 expose;change (rename_term (fun i=>28+i) ?t) with (up 28 t);repeat rewrite ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma one_sub c Q Z p table f:subst_formula f (one c Q Z p table)=one c (subst_parameters f Q)(subst_parameters f Z)(sub f p)(subst_term f table).
Proof. unfold one;rewrite ArithmeticUniversalBlocks.block_subst,bound_sub,rule_sub,!up_parameters_subst,ArithmeticGroundHornSyntax.lifted_up;
 expose;change (rename_term (fun i=>28+i) ?t) with (up 28 t);repeat rewrite ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma closed_ext Q Z p q table (e0:p 0=q 0)(e5:p 5=q 5):closed Q Z p table=closed Q Z q table.
Proof. unfold closed,one,bound,ArithmeticFusedSymbolicSortedSite.charges;expose;rewrite e0,e5;reflexivity. Qed.
Lemma closed_ren Q Z p table f:rename_formula f (closed Q Z p table)=closed (rename_parameters f Q)(rename_parameters f Z)(ren f p)(rn f table).
Proof. unfold closed;cbn [rename_formula];rewrite !one_ren;reflexivity. Qed.
Lemma closed_sub Q Z p table f:subst_formula f (closed Q Z p table)=closed (subst_parameters f Q)(subst_parameters f Z)(sub f p)(subst_term f table).
Proof. unfold closed;cbn [subst_formula];rewrite !one_sub;reflexivity. Qed.
Local Lemma shift_sub Q f:subst_parameters (lift_subst f)(rename_parameters S Q)=rename_parameters S (subst_parameters f Q).
Proof. unfold subst_parameters,rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply ArithmeticDigitSubstitution.lift_shift. Qed.
Lemma guard_ren Q Z p f:rename_formula (lift_rename f)(guard Q Z p)=guard (rename_parameters f Q)(rename_parameters f Z)(ren f p).
Proof. unfold guard;rewrite closed_ren,!parameters_shift;apply closed_ext;apply ArithmeticFormulaActions.rename_shift. Qed.
Lemma guard_sub Q Z p f:subst_formula (lift_subst f)(guard Q Z p)=guard (subst_parameters f Q)(subst_parameters f Z)(sub f p).
Proof. unfold guard;rewrite closed_sub,!shift_sub;apply closed_ext;apply ArithmeticDigitSubstitution.lift_shift. Qed.
Lemma guard_inst Q Z p U:inst U (guard Q Z p)=closed Q Z p U.
Proof. unfold inst,guard;rewrite closed_sub,!parameters_inst;apply closed_ext;apply ArithmeticEquality.instantiate_shift_term. Qed.
Lemma path_ren Q Z p root s f:rename_formula f (path Q Z p root s)=path (rename_parameters f Q)(rename_parameters f Z)(ren f p)(rn f root)(ren f s).
Proof. unfold path,ceiling;rewrite ArithmeticFusedPathClosure.path_ren,guard_ren,vertex_ren,ArithmeticTermTowerBounds.iterate_rename,ArithmeticFusedSymbolicSortedSite.bound_ren;reflexivity. Qed.
Lemma path_sub Q Z p root s f:subst_formula f (path Q Z p root s)=path (subst_parameters f Q)(subst_parameters f Z)(sub f p)(subst_term f root)(sub f s).
Proof. unfold path,ceiling;rewrite ArithmeticFusedPathClosure.path_sub,guard_sub,vertex_sub,ArithmeticTermTowerBounds.iterate_subst,bound_sub;reflexivity. Qed.
Lemma path_bounded Q Z p root s:bounded (path Q Z p root s).
Proof. unfold path,guard,closed,one,rule;apply ArithmeticFusedPathClosure.path_bounded,bounded_and;apply ArithmeticBoundedQuantifierBlocks.alls_bounded;
 repeat first [apply ArithmeticFusedSymbolicSortedSite.state_bounded|apply ArithmeticFusedSymbolicSortedEdge.link_bounded|apply ArithmeticBoundedDigits.ArithmeticBoundedDigits.digit_bounded|apply bounded_imp|constructor]. Qed.
End ArithmeticFusedSymbolicSortedGraph.
Print Assumptions ArithmeticFusedSymbolicSortedGraph.path_bounded.
