(** A principal application pair reads the two operator classifiers, the
    common operand and both original result substitutions from its clauses.
    Projection and instantiation occupy consecutive parts of one digit. *)
From Stdlib Require Import List.
From ManuscriptSourceStageTyping Require ComparisonQuery ProductFormation ProductChoice CodomainPacket InstanceFrame InstancePacket.
From ManuscriptSourceTyping Require FormationSites.
From ManuscriptUntaggedEquality Require ErasedCut SourceBase InstanceModels ProjectionPrices Sites.
From ManuscriptArithmeticTyping Require TypingProgram.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCheckerRules ArithmeticTermTowerBounds ArithmeticNaturalFunctionality
 ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticCallArguments ArithmeticHornInstanceSyntax ArithmeticClauseInvariant ArithmeticHornProofs.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation pi:=(binary TPi). Local Abbreviation ap:=(binary TApp).
Local Abbreviation row Q O op xs:=(fact O(Succ Q)op xs).
Definition fields Q O a:=And(row Q O Natural[a 0;a 2])
 (And(row Q O Scope[a 2;a 4])(And(row Q O Scope[Succ(a 2);a 5])
 (And(row Q O Scope[a 2;a 7])(row Q O Substitute[Zero;a 7;a 5;a 8])))).
Lemma inspect G Q O a (cl:derives G(FormationSites.premises Q O ArithmeticCheckerRules.rule_application a)):
 derives G(fields Q O a).
Proof.
 unfold FormationSites.premises in cl;cbn [ArithmeticCheckerRules.rule_application ArithmeticHornProofs.premises make map ArithmeticClauseInvariant.values] in cl;
 cbv beta iota zeta delta [ArithmeticClauseInvariant.values ArithmeticClauseInvariant.formulas map] in cl.
 rewrite !ArithmeticCallSyntax.invoke_subst,!ArithmeticHornInstanceSyntax.predicate_inst in cl.
 unfold fields;let rec pick h:=first[exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in pick r] in
 repeat first[pick cl|apply and_intro].
Qed.
Theorem from_children (agree:ErasedCut.agrees) G Q O tag W R S H z a b ca cb F F' U U'
 (e:=InstanceFrame.frame Q O tag W R S H)(site:=InstanceFrame.sites e)
 (raw:derives G(model Q O(Succ Q)))(tables:derives G(Sites.tables site))
 (rw:derives G(Le(it 768 Q)W))(sw:derives G(Le(it 768 Q)S))
 (ws:derives G(Le W z))(ss:derives G(Le S z))
 (depth:derives G(Eq(a 0)(b 0)))(subject:derives G(Eq(ap(a 6)(a 7))(ap(b 6)(b 7))))
 (first:derives G(FormationSites.premises Q O ArithmeticCheckerRules.rule_application a))
 (second:derives G(FormationSites.premises Q O ArithmeticCheckerRules.rule_application b))
 (left:derives G(row Q O Tree[ca;tj(a 0)(a 1)(a 6)(pi(a 4)(a 5))]))
 (right:derives G(row Q O Tree[cb;tj(b 0)(b 1)(b 6)(pi(b 4)(b 5))]))
 (fn:derives G(ComparisonQuery.output site z(a 2)(pi(a 4)(a 5))(pi(b 4)(b 5))F F'))
 (arg:derives G(ComparisonQuery.output site z(a 2)(a 4)(b 4)U U')):
 derives G(ComparisonQuery.output site(it 3752(it ProjectionPrices.storage z))(a 2)(a 8)(b 8)(ap F U)(ap F' U')).
Proof.
 pose(L:=inspect _ _ _ _ first). pose(B:=inspect _ _ _ _ second).
 pose(nd:=ArithmeticCheckerFacts.two_equal _ _ _ _ _ _ _ _ (symmetry _ _ _ depth)(eq_reflexivity _ _)(and_left _ _ _ B)).
 pose(eq:=ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ raw nd(and_left _ _ _ L)).
 pose(same:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ subject).
 pose(p:=and_right _ _ _ L). pose(q:=and_right _ _ _ B).
 pose(ls:=and_left _ _ _(and_right _ _ _ p)). pose(rs:=and_left _ _ _(and_right _ _ _ q)).
 pose(dom:=ArithmeticCheckerFacts.two_equal _ _ _ _ _ _ _ _ eq(eq_reflexivity _ _)(and_left _ _ _ q)).
 pose(body:=ArithmeticCheckerFacts.two_equal _ _ _ _ _ _ _ _ (successor _ _ _ eq)(eq_reflexivity _ _)rs).
 pose(A:=ProductChoice.from_parts _ _ _ _ _ _ _ _ _ _ _ raw tables rw sw
  (ProductFormation.classifier_bound _ _ _ _ _ _ _ _ left)(and_left _ _ _ p)ls).
 pose(B':=ProductChoice.from_parts _ _ _ _ _ _ _ _ _ _ _ raw tables rw sw
  (ProductFormation.classifier_bound _ _ _ _ _ _ _ _ right)dom body).
 pose(projected:=CodomainPacket.allocated _ _ _ _ _ _ _ _ tables ws ss(and_right _ _ _ fn)A B').
 pose(l:=and_right _ _ _(and_right _ _ _ p)). pose(r:=and_right _ _ _(and_right _ _ _ q)).
 pose(cut:=ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)
  (symmetry _ _ _ same)(eq_reflexivity _ _)(eq_reflexivity _ _)(and_right _ _ _ r)).
 apply and_intro;[exact(ArithmeticBinaryConstructors.binary_equal _ _ _ _ _ _(and_left _ _ _ fn)(and_left _ _ _ arg))|].
 eapply (InstancePacket.from_scopes agree G e _ (a 2)(a 7)(a 5)(b 5)(a 8)(b 8)).
 - constructor;[exact raw|exact tables|exact(transitive _ _ _ _(SourceBase.fee _ _)rw)|
   exact(transitive _ _ _ _ ws(ArithmeticTermTowerBounds.increasing ProjectionPrices.storage G z))|
   exact(and_left _ _ _ l)|exact(and_right _ _ _ l)|exact cut].
 - exact(transitive _ _ _ _(SourceBase.fee _ _)sw).
 - exact ls.
 - exact body.
 - exact projected.
Qed.
Print Assumptions from_children.
