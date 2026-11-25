(** The concrete bounded site predicate reconstructs the subject at a
    formed, normalized output classifier in every paid target context.
    The ambient target provides the formula's two quantifier bounds. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedSymbolicPlateauPredicate ArithmeticFusedSymbolicTargetWindow ArithmeticParallelPassObservation ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticGroundHornSyntax ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSymbolicLambdaMotive.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation sub:=ArithmeticParallelPassObservation.sub.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window.
Local Abbreviation rel T W op xs:=(ArithmeticNormalizedFacts.fact T (Succ W) op xs). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation value:=ArithmeticFusedSymbolicPlateauPredicate.value.
Definition point B W T (s:nat->term) D C:=Imp (win B (s 1) D)
 (Imp (rel T W ArithmeticNormalizedProgram.Normal [s 0;s 11])
 (Imp (rel T W ArithmeticNormalizedProgram.Typing [s 0;D;s 11;C])
 (rel T W ArithmeticNormalizedProgram.Typing [s 0;D;s 8;s 11]))).
Definition test B W T s:=ArithmeticBoundedQuantifierBlocks.alls 2 W (point (up 2 B)(up 2 W)(up 2 T)(ren (fun i=>2+i)s)(Var 1)(Var 0)).
Definition template:=test (Var 17)(Var 18)(Var 19)Var.
Definition env Q Z (i:nat):=match i with 0=>normal_bound Q|1=>normal_bound Z|_=>normal_table Z end.
Definition result Q Z s:=test (normal_bound Q)(normal_bound Z)(normal_table Z)s.
Lemma point_ren B W T s D C f:rename_formula f (point B W T s D C)=point (rn f B)(rn f W)(rn f T)(ren f s)(rn f D)(rn f C).
Proof. unfold point,ArithmeticNormalizedFacts.fact;cbn [rename_formula];rewrite ArithmeticFusedSymbolicTargetWindow.window_ren,!fact_rename;reflexivity. Qed.
Lemma point_sub B W T s D C f:subst_formula f (point B W T s D C)=point (subst_term f B)(subst_term f W)(subst_term f T)(sub f s)(subst_term f D)(subst_term f C).
Proof. unfold point,ArithmeticNormalizedFacts.fact;cbn [subst_formula];rewrite ArithmeticFusedSymbolicTargetWindow.window_sub,!fact_subst;reflexivity. Qed.
Lemma test_ren B W T s f:rename_formula f (test B W T s)=test (rn f B)(rn f W)(rn f T)(ren f s).
Proof. unfold test;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,!ArithmeticBoundedClauseSyntax.up_rename;unfold point,ren;
 change (rename_term (fun i=>2+i) ?t) with (up 2 t);repeat rewrite ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma test_sub B W T s f:subst_formula f (test B W T s)=test (subst_term f B)(subst_term f W)(subst_term f T)(sub f s).
Proof. unfold test;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,!ArithmeticGroundHornSyntax.lifted_up;unfold point,ren,sub;
 change (rename_term (fun i=>2+i) ?t) with (up 2 t);repeat rewrite ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma template_bounded:bounded template.
Proof. unfold template,test,point,win,ArithmeticPairEnvelope.ArithmeticPairEnvelope.envelope;apply ArithmeticBoundedQuantifierBlocks.alls_bounded;
 repeat first [apply fact_bounded|apply bounded_imp|constructor]. Qed.
Lemma evaluate Q Z s:value template (env Q Z)s=result Q Z s.
Proof. unfold template,value;rewrite test_sub;reflexivity. Qed.
Lemma moved Q Z s f:rename_formula f (result Q Z s)=result (rename_parameters f Q)(rename_parameters f Z)(ren f s).
Proof. apply test_ren. Qed.
Definition use G Q Z (s:nat->term) D C (v:derives G (result Q Z s))(w:derives G (win (normal_bound Q)(s 1)D))
 (nz:derives G (nf Z (s 0)(s 11)))(tz:derives G (ty Z (s 0)D(s 11)C)):derives G (ty Z (s 0)D(s 8)(s 11)).
Proof.
 pose (a:=fun i=>nth i [C;D] Zero). pose (cap:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)
 [s 0;D;s 11;C] i tz)).
 assert (fit:forall i,i<2->derives G (Le (a i)(normal_bound Z))) by (intros [|[|j]] h;try lia;[exact (cap 3)|exact (cap 1)]).
 pose proof (ArithmeticUniversalBlocks.assigned 2 G (normal_bound Z) _ a fit v) as h.
 rewrite point_sub,!ArithmeticLocalAssignments.assign_up in h;unfold point,ren,sub in h;change (rename_term (fun i=>2+i) ?t) with (up 2 t) in h;repeat rewrite ArithmeticLocalAssignments.assign_up in h.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ h w) nz) tz).
Qed.
Definition intro G Q Z (s:nat->term) (go:forall J f D C,mv G J f->derives J (win (rn f (normal_bound Q))(rn f(s 1)) D)->
 derives J (nf (rename_parameters f Z)(rn f(s 0))(rn f(s 11)))->derives J (ty (rename_parameters f Z)(rn f(s 0))D(rn f(s 11)) C)->
 derives J (ty (rename_parameters f Z)(rn f(s 0))D(rn f(s 8))(rn f(s 11)))):derives G (result Q Z s).
Proof.
 unfold result,test;apply ArithmeticBoundedQuantifierBlocks.introduce;do 3 apply imp_intro;set (f:=fun j=>2+j).
 match goal with |-derives ?J _=>assert (m:mv G J f) by (intros F d;do 3 apply under;apply ArithmeticBoundedQuantifierBlocks.push;exact d) end.
 apply (go _ f (Var 1)(Var 0) m);[do 2 apply under;apply here|apply under,here|apply here].
Qed.
End ArithmeticFusedSymbolicLambdaMotive.
Print Assumptions ArithmeticFusedSymbolicLambdaMotive.use.
