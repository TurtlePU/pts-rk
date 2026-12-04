(** Price both ends from the actual source and emitted tagger rows. Recover
    the numeral premises from the original checker guards at the two nodes. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticHornInstanceSyntax ArithmeticCallSyntax
 ArithmeticModelCarrier ArithmeticOperationLeaves ArithmeticPairDeductions.
From ManuscriptFullCutSyntax Require Bank Nodes.
From ManuscriptFormationGraph Require TaggedReplay RuleGraph.
From ManuscriptArithmeticDecoration Require SubjectTags Storage RuleStorage.
From ManuscriptShiftNodes Require Node Edges Guards Space.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions SubjectTags.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw W R:=(ArithmeticCheckerFacts.model W R(Succ W)).
Local Abbreviation tag W H ps a op t m:=(SubjectTags.row(Storage.ceiling W)H(Node.key op a ps)t m).
Lemma variable_number G V R a (guard:derives G(RuleGraph.guard V R RuleGraph.variable a)):
 derives G(fact R(Succ V)Natural[a 4;a 5]).
Proof.
 unfold RuleGraph.guard in guard;cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules
 ArithmeticCheckerRules.rule_variable make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map
 ArithmeticClauseInvariant.formulas]in guard.
 pose proof(and_left _ _ _(and_right _ _ _(and_right _ _ _ guard)))as h.
 rewrite ArithmeticHornInstanceSyntax.predicate_inst,ArithmeticCallSyntax.invoke_subst in h;exact h.
Qed.
Lemma numbers G W R Q S X P op a b (old:derives G(raw W R))(new:derives G(raw Q S))(out:derives G(raw X P))
 (wx:le G W X)(qx:le G Q X)(left:derives G(RuleGraph.guard W R(TaggedReplay.instruction op)a))
 (right:derives G(RuleGraph.guard Q S(TaggedReplay.instruction op)b)):Nodes.numbers G X P op a b.
Proof.
 destruct op;cbn [Nodes.numbers];try exact tt.
 - exact(Guards.numbers _ _ _ _ _ sort_case a old out wx left).
 - split;[exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ wx old out(variable_number _ _ _ _ left))|
   exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ qx new out(variable_number _ _ _ _ right))].
 - exact(Guards.numbers _ _ _ _ _ product_case a old out wx left).
Qed.
Lemma sort_rank G Q S k v a b (dst:derives G(raw Q S))
 (subject:derives G(Bank.cut Q S k v(unary TSort a)(unary TSort b))):derives G(Eq a b).
Proof. apply ArithmeticEquality.symmetry.
 exact(ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ dst subject)).
Qed.
Theorem at_rows G W R H Q S F X P k u ub op a b ps qs l r t m y n
 (bank:Bank.frame G(Space.fields W Q)X P k u)(old:derives G(raw W R))(new:derives G(raw Q S))
 (grow:le G W Q)(left:derives G(RuleGraph.guard W R(TaggedReplay.instruction op)a))
 (right:derives G(RuleGraph.guard Q S(TaggedReplay.instruction op)b))
 (ltag:derives G(tag W H ps a op t m))(rtag:derives G(tag Q F qs b op y n))
 (lx:derives G(Eq(Node.full op a l)t))(ry:derives G(Eq(Node.full op b r)y))
 (ranks:Nodes.ranks G op a b)(calls:Nodes.children G X P k u ub op a b l r):
 derives G(Bank.cut X P k u t y).
Proof.
 pose(qx:=transitive _ _ _ _(Space.raw_room G W Q)(Bank.room bank)).
 pose(ns:=numbers _ _ _ _ _ _ _ _ _ _ old new(Bank.model0 bank)(transitive _ _ _ _ grow qx)qx left right).
 pose(lo:=left_equality _ _ _ _(ArithmeticEquality.symmetry _ _ _ lx)
  (transitive _ _ _ _(RuleStorage.field_of_row _ _ _ _ _ _ 1 ltag)(Space.original G W Q))).
 pose(hi:=left_equality _ _ _ _(ArithmeticEquality.symmetry _ _ _ ry)
  (transitive _ _ _ _(RuleStorage.field_of_row _ _ _ _ _ _ 1 rtag)(Space.target G W Q))).
 exact(Bank.endpoints _ _ _ _ _ _ _ _ _ lx ry(Nodes.full _ _ _ _ _ _ _ _ _ _ _ _ bank lo hi ns ranks calls)).
Qed.
Print Assumptions sort_rank.
Print Assumptions at_rows.
