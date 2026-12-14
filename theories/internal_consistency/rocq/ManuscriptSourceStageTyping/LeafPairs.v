(** Principal pairs with the same raw context. The variable rule's written
    index is decoded in the original checker, including positive lookup. *)
From Stdlib Require Import List.
From ManuscriptSourceStageTyping Require ComparisonQuery.
From ManuscriptSourceTyping Require FormationSites VariableLift.
From ManuscriptUntaggedEquality Require Sites StagePrices Occurrence OccurrenceRows ReflexiveStep.
From ManuscriptArithmeticTyping Require TypingProgram.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticTermTowerBounds
 ArithmeticCallArguments ArithmeticTreeDeductions ArithmeticNaturalFunctionality ArithmeticLookupFunctionality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Section Principal.
Variables (G:list formula)(env:nat->term)(z n:term).
Let e:=Occurrence.sites env.
Let bill:=ArithmeticTermTowerBounds.iterate StagePrices.storage z.
Context (tables:derives G(Sites.tables e))(rw:derives G(Le(e 2)z))(rc:derives G(Le(e 3)z))(sw:derives G(Le(e 4)z)).
Theorem sorts u v (subject:derives G(Eq(TypingProgram.sort u)(TypingProgram.sort v))):
 derives G(ComparisonQuery.output e bill n(TypingProgram.sort(nc 0))(TypingProgram.sort(nc 0))
 (TypingProgram.sort u)(TypingProgram.sort v)).
Proof. exact(and_intro _ _ _ subject(ReflexiveStep.reflexive _ _ _ _ _ tables rw rc sw)). Qed.
Theorem variables Q R a b (raw:derives G(model Q R(Succ Q)))
 (contexts:derives G(Eq(a 1)(b 1)))(subject:derives G(Eq(TypingProgram.var(a 4))(TypingProgram.var(b 4))))
 (left:derives G(FormationSites.premises Q R ArithmeticCheckerRules.rule_variable a))
 (right:derives G(FormationSites.premises Q R ArithmeticCheckerRules.rule_variable b)):
 derives G(ComparisonQuery.output e bill n(a 6)(b 6)(TypingProgram.var(a 4))(TypingProgram.var(b 4))).
Proof.
 pose(A:=VariableLift.lookup_inputs _ _ _ _ left). pose(B:=VariableLift.lookup_inputs _ _ _ _ right).
 pose(code:=ArithmeticTreeDeductions.unary_injective _ _ _ _ subject).
 pose(aligned:=two_equal _ _ _ _ _ _ _ _ code(eq_reflexivity _ _)(and_left _ _ _ A)).
 pose(index:=ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ raw aligned(and_left _ _ _ B)).
 pose(L:=ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ contexts index(eq_reflexivity _ _)(and_right _ _ _ A)).
 pose(same:=ArithmeticLookupFunctionality.lookup_unique _ _ _ _ _ _ _ raw L(and_right _ _ _ B)).
 apply and_intro;[exact subject|].
 exact(OccurrenceRows.endpoints G env bill n(a 6)(a 6)n(a 6)(b 6)(eq_reflexivity _ _)(eq_reflexivity _ _)same
  (ReflexiveStep.reflexive _ _ _ _ _ tables rw rc sw)).
Qed.
End Principal.
Print Assumptions sorts.
Print Assumptions variables.
