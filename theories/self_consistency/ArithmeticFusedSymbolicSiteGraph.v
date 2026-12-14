(** Finite reachability from a specific captured call and target context.
    A vertex keeps all 17 physical site coordinates and the target context.
    Edges use the actual retained-link assertion and extend the target
    context with the named output annotation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicSiteBounds ArithmeticFusedSymbolicSiteStep
 ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicPlateauPredicate ArithmeticFusedPathClosure ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticFiniteSetActions ArithmeticFiniteComprehension ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticBoundedDigits ArithmeticTermTowerBounds
 ArithmeticGuardedStreamCertificate ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax.
Module ArithmeticFusedSymbolicSiteGraph.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation sub:=ArithmeticParallelPassObservation.sub.
Local Abbreviation lim:=ArithmeticFusedSymbolicSiteBounds.limit. Local Abbreviation state:=ArithmeticFusedSymbolicSite.state.
Local Abbreviation point:=ArithmeticFusedSymbolicSiteStep.point. Local Abbreviation xt:=(binary GExtend). Local Abbreviation member:=ArithmeticFiniteComprehension.member.
Local Abbreviation rad:=ArithmeticFusedSymbolicTargetWindow.radius.
Definition bound Q p q:=Add (lim Q p q)(rad(normal_bound Q)).
Definition vertex (s:nat->term) D:=tuple_term [D;s 0;s 1;s 2;s 3;s 4;s 5;s 6;s 7;s 8;s 9;s 10;s 11;s 12;s 13;s 14;s 15;s 16].
Definition ceiling Q p q:=ArithmeticTermTowerBounds.iterate (36*18) (bound Q p q).
Definition rule Q p q table D A s v:=Imp (state Q p q s)(Imp (point Q p q s A v)
 (Imp (member table (vertex s D))(member table (vertex v (xt D(v 17)))))).
Definition closed Q p q table:=ArithmeticBoundedQuantifierBlocks.alls 37 (bound Q p q)
 (rule (up_parameters 37 Q)(ren (fun j=>37+j)p)(ren (fun j=>37+j)q)(up 37 table)(Var 0)(Var 1)(fun i=>Var(2+i))(fun i=>Var(19+i))).
Definition guard Q p q:=closed (rename_parameters S Q)(ren S p)(ren S q)(Var 0).
Definition path Q p q root s D:=ArithmeticFusedPathClosure.path (ceiling Q p q)(guard Q p q)root (vertex s D).
Lemma bound_ren Q p q f:rn f (bound Q p q)=bound (rename_parameters f Q)(ren f p)(ren f q).
Proof. unfold bound,rad;cbn [rename_term];rewrite ArithmeticFusedSymbolicSiteBounds.limit_ren,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma bound_sub Q p q f:subst_term f (bound Q p q)=bound (subst_parameters f Q)(sub f p)(sub f q).
Proof. unfold bound,rad;cbn [subst_term];rewrite ArithmeticFusedSymbolicPlateauPredicate.limit_sub,ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma vertex_ren s D f:rn f (vertex s D)=vertex (ren f s)(rn f D).
Proof. unfold vertex;rewrite ArithmeticCallSyntax.tuple_rename;reflexivity. Qed.
Lemma vertex_sub s D f:subst_term f (vertex s D)=vertex (sub f s)(subst_term f D).
Proof. unfold vertex;rewrite ArithmeticCallSyntax.tuple_subst;reflexivity. Qed.
Lemma rule_ren Q p q table D A s v f:rename_formula f (rule Q p q table D A s v)=rule (rename_parameters f Q)(ren f p)(ren f q)(rn f table)(rn f D)(rn f A)(ren f s)(ren f v).
Proof. unfold rule;cbn [rename_formula];rewrite ArithmeticFusedSymbolicSite.state_ren,ArithmeticFusedSymbolicSiteStep.point_ren,!ArithmeticFiniteSetActions.member_rename,!vertex_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma rule_sub Q p q table D A s v f:subst_formula f (rule Q p q table D A s v)=rule (subst_parameters f Q)(sub f p)(sub f q)(subst_term f table)(subst_term f D)(subst_term f A)(sub f s)(sub f v).
Proof. unfold rule;cbn [subst_formula];rewrite ArithmeticFusedSymbolicSite.state_sub,ArithmeticFusedSymbolicSiteStep.point_sub,!ArithmeticFiniteSetActions.member_subst,!vertex_sub,ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Local Ltac expand_rule:=unfold rule,point,ArithmeticFusedSymbolicSiteStep.link,state,ArithmeticFusedSymbolicSite.receipt,vertex,ren,sub.
Lemma closed_ren Q p q table f:rename_formula f (closed Q p q table)=closed (rename_parameters f Q)(ren f p)(ren f q)(rn f table).
Proof. unfold closed;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,bound_ren,rule_ren,up_parameters_rename,ArithmeticBoundedClauseSyntax.up_rename;expand_rule;
 change (rename_term (fun i=>37+i) ?t) with (up 37 t);repeat rewrite ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma closed_sub Q p q table f:subst_formula f (closed Q p q table)=closed (subst_parameters f Q)(sub f p)(sub f q)(subst_term f table).
Proof. unfold closed;rewrite ArithmeticUniversalBlocks.block_subst,bound_sub,rule_sub,up_parameters_subst,ArithmeticGroundHornSyntax.lifted_up;expand_rule;
 change (rename_term (fun i=>37+i) ?t) with (up 37 t);repeat rewrite ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma guard_ren Q p q f:rename_formula (lift_rename f)(guard Q p q)=guard (rename_parameters f Q)(ren f p)(ren f q).
Proof. unfold guard;rewrite closed_ren,parameters_shift;unfold closed,bound,lim,ArithmeticFusedSymbolicSiteBounds.charges;expand_rule;repeat rewrite ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Local Lemma shift_sub Q f:subst_parameters (lift_subst f)(rename_parameters S Q)=rename_parameters S (subst_parameters f Q).
Proof. unfold subst_parameters,rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply ArithmeticDigitSubstitution.lift_shift. Qed.
Lemma guard_sub Q p q f:subst_formula (lift_subst f)(guard Q p q)=guard (subst_parameters f Q)(sub f p)(sub f q).
Proof. unfold guard;rewrite closed_sub,shift_sub;unfold closed,bound,lim,ArithmeticFusedSymbolicSiteBounds.charges;expand_rule;repeat rewrite ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma guard_inst Q p q U:inst U (guard Q p q)=closed Q p q U.
Proof. unfold inst,guard;rewrite closed_sub,parameters_inst;unfold closed,bound,lim,ArithmeticFusedSymbolicSiteBounds.charges;expand_rule;
 change (rename_term S ?t) with (shift_term t);repeat rewrite ArithmeticEquality.instantiate_shift_term;reflexivity. Qed.
Lemma path_ren Q p q root s D f:rename_formula f (path Q p q root s D)=path (rename_parameters f Q)(ren f p)(ren f q)(rn f root)(ren f s)(rn f D).
Proof. unfold path,ceiling;rewrite ArithmeticFusedPathClosure.path_ren,guard_ren,vertex_ren,ArithmeticTermTowerBounds.iterate_rename,bound_ren;reflexivity. Qed.
Lemma path_sub Q p q root s D f:subst_formula f (path Q p q root s D)=path (subst_parameters f Q)(sub f p)(sub f q)(subst_term f root)(sub f s)(subst_term f D).
Proof. unfold path,ceiling;rewrite ArithmeticFusedPathClosure.path_sub,guard_sub,vertex_sub,ArithmeticTermTowerBounds.iterate_subst,bound_sub;reflexivity. Qed.
Lemma bounded_path Q p q root s D:bounded (path Q p q root s D).
Proof. unfold path,guard,closed,rule,point,ArithmeticFusedSymbolicSiteStep.link;
 apply ArithmeticFusedPathClosure.path_bounded,ArithmeticBoundedQuantifierBlocks.alls_bounded;repeat first
 [apply ArithmeticFusedSymbolicSite.state_bounded|apply fact_bounded|apply ArithmeticBoundedDigits.digit_bounded|apply bounded_imp|apply bounded_and|constructor]. Qed.
End ArithmeticFusedSymbolicSiteGraph.
Print Assumptions ArithmeticFusedSymbolicSiteGraph.bounded_path.
