(** Inspect one original typing Rule row. The six branches retain all
    bounded local assignments, clause premises, tests and literal children. *)
From Stdlib Require Import List Lia.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptSourceTyping Require FormationSites.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticSourceTreeInduction ArithmeticTypedSourceGenerationRules
 ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules ArithmeticCheckerRules ArithmeticClauseArguments
 ArithmeticClauseAssignments ArithmeticClauseInvariant ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticGroundHornSyntax
 ArithmeticHornCases ArithmeticHornProofs ArithmeticTreeCodes ArithmeticHornInstanceSyntax ArithmeticFormulaSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticCheckerRules.ArithmeticCheckerRules ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction ArithmeticHornProofs.ArithmeticHornProofs
 ArithmeticEquality.ArithmeticEquality ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn := rename_term.
Local Abbreviation st := subst_term.
Definition clause k := match k with
 |SubjectTags.sort_case=>rule_sort |SubjectTags.variable_case=>rule_variable |SubjectTags.product_case=>rule_product
 |SubjectTags.lambda_case=>rule_lambda |SubjectTags.application_case=>rule_application |SubjectTags.conversion_case=>rule_conversion end.
Definition shape k : layout(clause k).
Proof. destruct k;cbv[clause];lazymatch goal with |-layout ?cl=>
 let a:=eval cbv beta iota zeta delta [head cl make] in (head cl) in
 lazymatch a with invoke Rule [?r;?j;codes ?js]=>exact (Layout cl r j js eq_refl) end end. Defined.
Definition key k a := st a(rule_code(shape k)).
Definition judgment_of k a := st a(judgment(shape k)).
Definition subjudgments k a := map(st a)(subgoals(shape k)).
Definition tests k a := subst_formula a(ArithmeticClauseInvariant.tests(clause k)).
Lemma list_id xs:map(st Var)xs=xs.
Proof. induction xs as [|x xs H];[reflexivity|cbn[map];rewrite subst_term_identity,H;reflexivity]. Qed.

Section Read.
Variables (G:list formula)(W R d C s T key0 js:term)(Z:formula).
Variable use:forall k J f a,mv G J f ->
 (forall i,i<local_count(clause k)->derives J(Le(a i)(rn f W))) ->
 derives J(Eq(key k a)(rn f key0)) ->
 derives J(Eq(judgment_of k a)(tj(rn f d)(rn f C)(rn f s)(rn f T))) ->
 derives J(Eq(codes(subjudgments k a))(rn f js)) ->
 derives J(tests k a) -> derives J(FormationSites.premises(rn f W)(rn f R)(clause k)a) ->
 derives J(rename_formula f Z).

Local Lemma matching k : ArithmeticHornCases.branch(clause k)G W R(Succ W)(invoke Rule[key0;tj d C s T;js])Z.
Proof.
 set(c:=clause k). set(n:=local_count c).
 pose(args:=[rule_code(shape k);judgment(shape k);codes(subgoals(shape k))]).
 unfold ArithmeticHornCases.branch.
 match goal with |-derives (?F::?J) _ => pose(m:=ArithmeticSourceModelWitnesses.under_block n G W F);
  pose(mat:=here J F) end.
 match type of mat with derives ?J _=>pose(val:=ArithmeticClauseArguments.argument J c R (Succ W) Rule args [key0;tj d C s T;js]) end.
 apply(use k _ (fun i=>n+i) Var m).
 - intros i within;apply under,ArithmeticClauseAssignments.variable_bound;exact within.
 - unfold key;rewrite subst_term_identity;exact(val 0(head_agreement(shape k))mat).
 - unfold judgment_of;rewrite subst_term_identity.
   pose proof(val 1(head_agreement(shape k))mat)as E;cbn[args nth]in E;unfold up in E.
   rewrite ArithmeticTypedSourceTreeViews.tj_rename in E;exact E.
 - unfold subjudgments;rewrite list_id;exact(val 2(head_agreement(shape k))mat).
 - unfold tests;rewrite ArithmeticFormulaSubstitution.subst_formula_identity;exact(and_left _ _ _(and_right _ _ _ mat)).
 - unfold FormationSites.premises;rewrite list_id;exact(and_right _ _ _(and_right _ _ _ mat)).
Qed.

Theorem from_rule (md:derives G(model W R(Succ W)))(raw:derives G(fact R(Succ W)Rule[key0;tj d C s T;js])):
 derives G Z.
Proof.
 eapply ArithmeticHornCases.checker;[|exact md|exact(and_left _ _ _ raw)|exact(and_right _ _ _ raw)].
 repeat split; first [exact(matching SubjectTags.sort_case)|exact(matching SubjectTags.variable_case)|
 exact(matching SubjectTags.product_case)|exact(matching SubjectTags.lambda_case)|
 exact(matching SubjectTags.application_case)|exact(matching SubjectTags.conversion_case)|
 apply false_elim;eapply(ArithmeticTypedSourceGenerationRules.reject _ _ _ _ _ _ _ _ _ _ GEmpty);[reflexivity|reflexivity|discriminate]|
 apply false_elim;eapply(ArithmeticTypedSourceGenerationRules.reject _ _ _ _ _ _ _ _ _ _ ERefl);[reflexivity|reflexivity|discriminate]|
 exact tt].
Qed.
End Read.
Print Assumptions from_rule.
