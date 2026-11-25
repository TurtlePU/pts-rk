(** A bounded induction row ranges over all 17 physical site coordinates.
    The first 17 free variables of the supplied arithmetic formula stand
    for these coordinates. Its other free variables are parameters. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticFormulaSubstitution ArithmeticSubstitutionComposition ArithmeticCallSyntax ArithmeticNormalHistorySyntax ArithmeticFiniteSetActions ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicSiteBounds
 ArithmeticParallelPassObservation ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticUniversalBlocks
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticInductionSyntax ArithmeticClauseAssignments ArithmeticSourceModelWitnesses ArithmeticClauseRenaming.
Module ArithmeticFusedSymbolicPlateauPredicate.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation sub:=ArithmeticParallelPassObservation.sub.
Local Abbreviation lim:=ArithmeticFusedSymbolicSiteBounds.limit. Local Abbreviation state:=ArithmeticFusedSymbolicSite.state.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Definition assignment (params site:nat->term) i:=if i <? 17 then site i else params (i-17).
Definition value A params site:=subst_formula (assignment params site) A.
Lemma value_ren A params site f:rename_formula f (value A params site)=value A (ren f params)(ren f site).
Proof. unfold value;rewrite ArithmeticFormulaActions.rename_subst_formula;apply ArithmeticFormulaSubstitution.subst_formula_ext;intro i;unfold assignment,ren;destruct (i <? 17);reflexivity. Qed.
Lemma value_sub A params site f:subst_formula f (value A params site)=value A (sub f params)(sub f site).
Proof. unfold value;rewrite ArithmeticSubstitutionComposition.formula_comp;apply ArithmeticFormulaSubstitution.subst_formula_ext;intro i;unfold assignment,sub;destruct (i <? 17);reflexivity. Qed.
Lemma value_ext A params site params' site' (pe:forall i,params i=params' i)(se:forall i,i<17->site i=site' i):value A params site=value A params' site'.
Proof. unfold value;apply ArithmeticFormulaSubstitution.subst_formula_ext;intro i;unfold assignment;destruct (i <? 17) eqn:h;[apply se,Nat.ltb_lt,h|apply pe]. Qed.
Definition point Q p q A params i (s:nat->term):=Imp (Eq (s 15) i)(Imp (state Q p q s)(value A params s)).
Definition row Q p q A params i:=ArithmeticBoundedQuantifierBlocks.alls 17 (lim Q p q)
 (point (up_parameters 17 Q)(ren (fun j=>17+j)p)(ren (fun j=>17+j)q) A (ren (fun j=>17+j)params)(up 17 i)Var).
Definition predicate Q p q A params:=row (rename_parameters S Q)(ren S p)(ren S q) A (ren S params)(Var 0).
Lemma point_ren Q p q A params i s f:rename_formula f (point Q p q A params i s)=point (rename_parameters f Q)(ren f p)(ren f q) A (ren f params)(rn f i)(ren f s).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticFusedSymbolicSite.state_ren,value_ren;reflexivity. Qed.
Lemma point_sub Q p q A params i s f:subst_formula f (point Q p q A params i s)=point (subst_parameters f Q)(sub f p)(sub f q) A (sub f params)(subst_term f i)(sub f s).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticFusedSymbolicSite.state_sub,value_sub;reflexivity. Qed.
Lemma row_ren Q p q A params i f:rename_formula f (row Q p q A params i)=row (rename_parameters f Q)(ren f p)(ren f q)A (ren f params)(rn f i).
Proof.
 unfold row;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,ArithmeticFusedSymbolicSiteBounds.limit_ren,up_parameters_rename,ArithmeticBoundedClauseSyntax.up_rename.
 unfold point,state,ArithmeticFusedSymbolicSite.receipt,ren;change (rename_term (fun i=>17+i) ?t) with (up 17 t);repeat rewrite ArithmeticBoundedClauseSyntax.up_rename.
 f_equal;f_equal;f_equal;apply value_ext;[intro j;apply ArithmeticBoundedClauseSyntax.up_rename|intros j hj;unfold rename_term;f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact hj].
Qed.
Lemma limit_sub Q p q f:subst_term f (lim Q p q)=lim (subst_parameters f Q)(sub f p)(sub f q).
Proof. unfold lim,ArithmeticFusedSymbolicSiteBounds.charges;rewrite ArithmeticCallSyntax.invoke_subst;cbn [map];rewrite !ArithmeticNormalHistorySyntax.storage_subst;reflexivity. Qed.
Lemma row_sub Q p q A params i f:subst_formula f (row Q p q A params i)=row (subst_parameters f Q)(sub f p)(sub f q)A (sub f params)(subst_term f i).
Proof.
 unfold row;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,limit_sub,up_parameters_subst,ArithmeticGroundHornSyntax.lifted_up.
 unfold point,state,ArithmeticFusedSymbolicSite.receipt,ren,sub;change (rename_term (fun i=>17+i) ?t) with (up 17 t);repeat rewrite ArithmeticGroundHornSyntax.lifted_up.
 f_equal;f_equal;f_equal;apply value_ext;[intro j;apply ArithmeticGroundHornSyntax.lifted_up|intros j hj;cbn [subst_term];apply ArithmeticGroundHornSyntax.lifts_before;exact hj].
Qed.
Lemma row_ext Q p q A params P Q' params' i (a:forall j,p j=P j)(b:forall j,q j=Q' j)(c:forall j,params j=params' j):
 row Q p q A params i=row Q P Q' A params' i.
Proof.
 unfold row,lim,ArithmeticFusedSymbolicSiteBounds.charges,point,state,ArithmeticFusedSymbolicSite.receipt,ren;
 rewrite (a 0),(a 5),(b 0),(b 5);f_equal;f_equal;f_equal;apply value_ext;[intro j;rewrite c;reflexivity|reflexivity].
Qed.
Lemma inst_row Q p q A params i:inst i (predicate Q p q A params)=row Q p q A params i.
Proof. unfold inst,predicate;rewrite row_sub,parameters_inst;cbn [subst_term replace_zero];apply row_ext;intro j;apply ArithmeticEquality.instantiate_shift_term. Qed.
Local Lemma next_parameters Q:subst_parameters next_subst (rename_parameters S Q)=rename_parameters S Q.
Proof. unfold subst_parameters,rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext;apply ArithmeticOrderDeductions.next_shift. Qed.
Lemma next_row Q p q A params:subst_formula next_subst (predicate Q p q A params)=row (rename_parameters S Q)(ren S p)(ren S q)A(ren S params)(Succ(Var 0)).
Proof. unfold predicate;rewrite row_sub,next_parameters;cbn [subst_term next_subst];apply row_ext;intro j;apply ArithmeticOrderDeductions.next_shift. Qed.
Lemma bounded_row Q p q A params i (b:bounded A):bounded (row Q p q A params i).
Proof. unfold row,point;apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;[constructor|apply bounded_imp;[apply ArithmeticFusedSymbolicSite.state_bounded|apply ArithmeticFiniteSetActions.substitution_bounded,b]]. Qed.
Definition use G Q p q A params i s (r:derives G (row Q p q A params i))(eq:derives G (Eq(s 15)i))(site:derives G (state Q p q s)):
 derives G (value A params s).
Proof.
 pose proof (ArithmeticUniversalBlocks.assigned 17 G (lim Q p q) _ s (ArithmeticFusedSymbolicSiteBounds.field G Q p q s site) r) as a.
 rewrite point_sub,parameters_assign,ArithmeticLocalAssignments.assign_up in a;unfold point,state,ArithmeticFusedSymbolicSite.receipt,ren,sub in a;change (rename_term (fun i=>17+i) ?t) with (up 17 t) in a;
 repeat rewrite ArithmeticLocalAssignments.assign_up in a.
 pose (v:=imp_elim _ _ _ (imp_elim _ _ _ a eq) site).
 eapply (eq_rect _ (derives G) v);apply value_ext.
 - intro j;apply ArithmeticLocalAssignments.assign_up.
 - intros j hj;cbn [subst_term];apply ArithmeticLocalAssignments.assign_before;exact hj.
Qed.
Definition introduce G Q p q A params i (go:forall J f s,mv G J f->derives J (Eq(s 15)(rn f i))->
 derives J (state (rename_parameters f Q)(ren f p)(ren f q)s)->derives J (value A (ren f params)s)):
 derives G (row Q p q A params i).
Proof.
 unfold row;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro;set (f:=fun j=>17+j).
 match goal with |-derives ?J _=>assert (m:mv G J f) by (intros B d;do 2 apply under;apply ArithmeticBoundedQuantifierBlocks.push;exact d) end.
 apply (go _ f Var m);[apply under,here|apply here].
Qed.
End ArithmeticFusedSymbolicPlateauPredicate.
Print Assumptions ArithmeticFusedSymbolicPlateauPredicate.use.
