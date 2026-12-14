(** The single course-of-values induction used by both comparison
    directions. Its strict prefix can be specialized at any smaller sum. *)
From Stdlib Require Import List Lia.
From ManuscriptHeightComparison Require DepthQuery.
From ManuscriptSourceStageTyping Require ComparisonQuery.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticDecoration Require SubjectTags TagPackets.
From ManuscriptUntaggedEquality Require StagePacket Occurrence.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require RoundLogic.
From PTSrk.SelfConsistency Require Import ArithmeticUniversalBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
 ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticPrefixRules
 ArithmeticDigitSubstitution ArithmeticSubstitutionComposition ArithmeticClauseFormula.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Local Abbreviation st:=subst_term. Local Abbreviation rn:=rename_term.
Local Abbreviation mapped:=RoundLogic.mapped.
Local Abbreviation level:=DepthQuery.level.
Lemma branch_ext e d a b V H r (env:forall i,e i=d i)(fields:forall i,i<15->a i=b i):
 DepthQuery.branch e a V H r=DepthQuery.branch d b V H r.
Proof.
 unfold DepthQuery.branch,DepthQuery.inputs,ComparisonQuery.output.
 erewrite (Occurrence.packet_ext (ComparisonQuery.sites e)(ComparisonQuery.sites d)) by (intro i;apply env).
 repeat rewrite env;repeat rewrite fields by lia;reflexivity.
Qed.
Lemma level_ext e d V H r (env:forall i,e i=d i):level e V H r=level d V H r.
Proof.
 unfold level,DepthQuery.level,ComparisonQuery.limit;repeat rewrite env.
 apply(f_equal(alls 15 _)),branch_ext;[intro i;unfold mapped;rewrite env;reflexivity|auto].
Qed.
Lemma level_sub e V H r s:subst_formula s(level e V H r)=level(mapped(st s)e)(st s V)(st s H)(st s r).
Proof.
 unfold level,DepthQuery.level;rewrite ArithmeticUniversalBlocks.block_subst,DepthQuery.branch_sub,!ArithmeticGroundHornSyntax.lifted_up.
 unfold ComparisonQuery.limit;cbn[st];rewrite TagPackets.ceiling_sub.
 apply(f_equal(alls 15 _)),branch_ext.
 - intro i;apply ArithmeticGroundHornSyntax.lifted_up.
 - intros i b;apply ArithmeticGroundHornSyntax.lifts_before,b.
Qed.
Lemma level_ren e V H r f:rename_formula f(level e V H r)=level(act f e)(rn f V)(rn f H)(rn f r).
Proof.
 rewrite <-ArithmeticDomainSyntax.variables_substitution,level_sub,!ArithmeticSubstitutionComposition.term_variables.
 apply level_ext;intro i;apply ArithmeticSubstitutionComposition.term_variables.
Qed.
Definition property e V H:=level(act S e)(shift_term V)(shift_term H)(Var 0).
Lemma inst_level e V H r:inst r(property e V H)=level e V H r.
Proof.
 unfold inst,property;rewrite level_sub,!ArithmeticEquality.instantiate_shift_term.
 apply level_ext;intro i;apply ArithmeticEquality.instantiate_shift_term.
Qed.
Lemma property_ren e V H f:rename_formula(lift_rename f)(property e V H)=property(act f e)(rn f V)(rn f H).
Proof.
 unfold property;rewrite level_ren,!ArithmeticFormulaActions.rename_shift.
 apply level_ext;intro i;apply ArithmeticFormulaActions.rename_shift.
Qed.
Definition prior e V H r:=before(property e V H)r.
Lemma prior_ren e V H r f:rename_formula f(prior e V H r)=prior(act f e)(rn f V)(rn f H)(rn f r).
Proof. unfold prior;rewrite before_rename,property_ren;reflexivity. Qed.
Theorem earlier G e V H r k (ih:derives G(prior e V H r))(strict:derives G(Le(Succ k)r)):
 derives G(level e V H k).
Proof. pose proof(ArithmeticPrefixRules.use_row _ _ _ _ ih strict)as D;rewrite inst_level in D;exact D. Qed.
Theorem induction G e V H (step:forall J f r,mv G J f ->
 derives J(prior(act f e)(rn f V)(rn f H)r) -> derives J(level(act f e)(rn f V)(rn f H)r)):
 derives G(All(property e V H)).
Proof.
 apply ArithmeticStrongInduction.course_of_values;[apply DepthQuery.small|apply all_intro,imp_intro].
 eapply(step _ S(Var 0));[intros A h;apply under,renaming;exact h|].
 unfold prior;rewrite <-(property_ren e V H S);apply here.
Qed.
Print Assumptions earlier.
Print Assumptions induction.
