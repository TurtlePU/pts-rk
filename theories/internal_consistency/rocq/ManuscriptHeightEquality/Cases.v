(** Interpret the original sixteen rules using height for tower payment
    and the physical proof code for structural induction. *)
From Stdlib Require Import List Lia.
From ManuscriptHeightEquality Require Rule Resources Measured AtHeight Beta.
From ManuscriptUntaggedEquality Require Import Occurrence.
From ManuscriptUntaggedEquality Require ErasedCut OccurrenceRows ReflexiveStep StructuralSteps MiddleStep ProductStep
 PriorOccurrence StagePrices.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourceTreeInduction ArithmeticSourcePremiseInduction
 ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticHornProofs ArithmeticCheckerRules ArithmeticTreeCodes
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTermTowerBounds ArithmeticTypedSourceApplicationRules.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerRules.ArithmeticCheckerRules ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction
 ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction.
Local Abbreviation rn:=rename_term.
Local Ltac extract p:=first[exact p|exact(and_left _ _ _ p)|let t:=constr:(and_right _ _ _ p)in extract t].
Lemma unsigned_at G e p tag t (different:tag_number tag<>tag_number ERefl):
 derives G(Measured.all_heights e p(unary tag t)).
Proof. apply Measured.publish;intros;rewrite ArithmeticArgumentPruning.unary_rename;apply OccurrenceRows.nonsigned,different. Qed.
Local Ltac unsigned:=
 intros G e c cs F raw root src ls test guards hist old;rewrite Measured.at_proof;
 apply unsigned_at;discriminate.
Local Ltac start cl:=
 intros G e c cs F raw root src ls test guards hist old;
 unfold assumptions in F;rewrite Resources.data_sub in F;change (derives G(Resources.data e))in F;
 cbn[cl ArithmeticHornProofs.premises make ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas]in guards;
 repeat rewrite ArithmeticHornInstanceSyntax.predicate_inst in guards;
 cbn[judgment rule_code subgoals]in root,ls|-*;rewrite Measured.at_proof;
 eapply(Rule.run G e c _ _ _ _ _ _ _ _ _ (Var 2) F);[exact root|exact ls|extract guards|exact hist|];
 intros J f h z move slot ask;
 pose(ctx:=AtHeight.resources _ _ _ _ slot);pose(pack:=Resources.fixed _ _ ctx);
 pose(ready:=and_left _ _ _ pack);pose(tables:=and_left _ _ _ ready);
 pose(rooms:=and_right _ _ _ (and_right _ _ _ pack));
 pose(rw:=AtHeight.raw_width _ _ _ _ slot);pose(sw:=AtHeight.six_width _ _ _ _ slot);
 try rewrite !ArithmeticBinaryConstructors.binary_rename.
Local Ltac child ask i dep guards:=exact(ask i _ _ _ _ _ dep eq_refl ltac:(extract guards)).
Local Ltac guard_at G m ps t:=let a:=fresh in assert(a:derives G t)by extract ps;
 let b:=fresh in pose proof(m _ a)as b;rewrite fact_rename in b;exact b.

Theorem original (agree:ErasedCut.agrees):rule_cases_with_prior Measured.invariant(Resources.data Var).
Proof.
 unfold rule_cases_with_prior;cbn[ArithmeticCheckerRules.rules cases_with_prior all_layouts fst snd].
 repeat split;try exact tt.
 1-8:unsigned.
 - start rule_reflexivity. exact(ReflexiveStep.reflexive J (Occurrence.sites(act f e)) z _ _ tables rw (AtHeight.raw_code _ _ _ _ slot)sw).
 - start rule_symmetry. eapply StructuralSteps.reverse;[exact sw|child ask 0 (Var 2) guards].
 - start rule_transitivity. eapply(MiddleStep.transitivity J _ _ _ _ _ _ _ z _ _ (rn f(Var 5)) _).
   + exact(Resources.original _ _ ctx).
   + exact tables.
   + exact(and_left _ _ _ rooms).
   + exact(and_left _ _ _ (and_right _ _ _ rooms)).
   + exact sw.
   + guard_at G move guards (fact(e 1)(Succ(e 0))Scope[Var 2;Var 5]).
   + child ask 0 (Var 2) guards.
   + child ask 1 (Var 2) guards.
 - start rule_beta. eapply(Beta.construct agree J (rn f(e 0))(rn f(e 1))(rn f(e 2))
    (rn f(e 3))(rn f(e 4))(rn f(e 5))(rn f(e 6)) z).
   + exact(Resources.original _ _ ctx).
   + exact tables.
   + exact(and_left _ _ _ rooms).
   + exact rw.
   + guard_at G move guards (fact(e 1)(Succ(e 0))Scope[Var 2;Var 7]).
   + guard_at G move guards (fact(e 1)(Succ(e 0))Substitute[Zero;Var 7;Var 6;Var 13]).
 - start rule_product_equality. eapply ProductStep.product;[exact ready|exact rw|child ask 0 (Var 2) guards|child ask 1 (Succ(Var 2)) guards].
 - start rule_lambda_equality. eapply StructuralSteps.abstraction;[exact tables|exact rw|child ask 1 (Succ(Var 2)) guards].
 - start rule_application_equality. eapply StructuralSteps.application;[exact tables|exact rw|child ask 0 (Var 2) guards|child ask 1 (Var 2) guards].
 - start rule_equality_conversion. eapply PriorOccurrence.widen;[child ask 0 (Var 2) guards|apply ArithmeticTermTowerBounds.increasing].
Qed.
Print Assumptions original.
