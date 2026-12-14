(** Lift the literal original variable rule at any supplied physical
    formation of its classifier. All seven six-rule register bounds come
    from those rows and the checked two-context telescope. *)
From Stdlib Require Import List.
From ManuscriptSourceTyping Require Import FormationSites PhysicalWrites Faithful.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Payment.
From ManuscriptArithmeticTyping Require TypingProgram HeadFacts.
From ManuscriptArithmeticDecoration Require SubjectTags TagPackets Storage.
From ManuscriptPassLabels Require CertificateLabels.
From AgreementIntegration Require AgreementRebase.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticCheckerRules ArithmeticModelCarrier
 ArithmeticClauseInvariant ArithmeticHornProofs ArithmeticHornInstanceSyntax ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerRules.ArithmeticCheckerRules
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).

Lemma lookup_inputs G Q R z (P:derives G(FormationSites.premises Q R rule_variable z)):
 derives G(And(row Q R Natural[z 4;z 5])(row Q R Lookup[z 1;z 5;z 6])).
Proof.
 unfold FormationSites.premises in P;cbn [rule_variable ArithmeticHornProofs.premises make map ArithmeticClauseInvariant.values] in P;
 cbv beta iota zeta delta [ArithmeticClauseInvariant.values ArithmeticClauseInvariant.formulas map] in P.
 rewrite !ArithmeticCallSyntax.invoke_subst,!ArithmeticHornInstanceSyntax.predicate_inst in P.
 pose(t:=and_right _ _ _(and_right _ _ _ P));exact(and_intro _ _ _(and_left _ _ _ t)(and_left _ _ _(and_right _ _ _ t))).
Qed.

Section AtVariable.
Context (G : list formula) (z : nat -> term)
 (wfcode dgrade cf A h g base Q R tags W P S J V H L K D E : term).
Context (raw:derives G(model Q R(Succ Q)))(receiving:derives G(model W P(Succ W)))(inc:derives G(Le Q W))
 (tagger:derives G(SubjectTags.model(Storage.ceiling Q)tags))
 (top:derives G(Le(SubjectTags.node SubjectTags.variable_case(variable_source z wfcode))Q))
 (s0:derives G(TypingProgram.model S P(Succ W)J))(six:derives G(TypingProgram.model V P(Succ W)H))
 (marks:derives G(CertificateLabels.model L K))(vfit:derives G(Le(width base)V))(lfit:derives G(Le(width base)L))
 (qroom:derives G(Le Q base))(troom:derives G(Le(Storage.ceiling Q)base))(sroom:derives G(Le S base))
 (original:derives G(FormationSites.premises Q R rule_variable z))
 (ctx:derives G(row S J Children[z 2;D;E])).
Local Abbreviation posted := (linked Q tags SubjectTags.variable_case(variable_source z wfcode)V H L K(z 2)D E
 (TypingProgram.node CVar[z 4])A g).

Theorem at_lookup
 (index:derives G(Faithful.output W P S J D E (z 5) A g))
 (chosen:derives G(formed Q R tags(z 0)(z 1)(z 6)dgrade cf A h g)): derives G posted.
Proof.
 pose(rows:=lookup_inputs _ _ _ _ original).
 pose(num:=and_left _ _ _ rows).
 pose(r:=and_left _ _ _(and_right _ _ _ chosen)). pose(tag:=and_left _ _ _(and_right _ _ _(and_right _ _ _ chosen))).
 pose(sv:=transitive _ _ _ _ sroom(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 _ _)vfit)).
 pose(copy:=fun op xs=>AgreementRebase.store G W P S J W P V H op xs receiving receiving(reflexive _ _)s0 six sv).
 assert(regs:Workspace.small G(variable_regs z D E A g)base).
 { intros [|[|[|[|[|[|[|i]]]]]]];first[
  exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 0 ctx)sroom)|
  exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 ctx)sroom)|
  exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 2 ctx)sroom)|
  exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 0 num)qroom)|
  exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 num)qroom)|
  exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 tag)troom)|
  exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 r)qroom)|destruct i;apply zero]. }
 apply and_intro;[exact(PhysicalWrites.source _ _ _ SubjectTags.variable_case _ tagger top tt)|].
 apply(PhysicalWrites.write G base W P V H L K SubjectTags.variable_case(variable_regs z D E A g)Zero Zero
 six marks vfit lfit regs(zero _ _)(zero _ _)).
 - apply and_intro;[exact(copy _ _ ctx)|apply and_intro;[exact(copy _ _(and_right _ _ _ index))|apply eq_reflexivity]].
 - apply and_intro;[exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ inc raw receiving num)|].
   apply and_intro;[exact(and_left _ _ _ index)|apply eq_reflexivity].
 - apply eq_reflexivity.
Qed.

Theorem at_formation
 (map0:derives G(faithful Q R tags W P S J(z 0)(z 1)D E))
 (chosen:derives G(formed Q R tags(z 0)(z 1)(z 6)dgrade cf A h g)): derives G posted.
Proof.
 pose(rows:=lookup_inputs _ _ _ _ original).
 apply at_lookup; [|exact chosen].
 exact(Faithful.read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ map0 (and_right _ _ _ rows)chosen).
Qed.
End AtVariable.
Print Assumptions at_lookup.
Print Assumptions at_formation.
