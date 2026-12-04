(** Match independently selected endpoint tags to the actual physical rule.
    At an original sort even unrelated formation proof codes agree. *)
From ManuscriptSourceSix Require Export TaggerFunction SignedReflexivity.
From ManuscriptArithmeticElaboration Require SortOccurrence LeafOccurrence.
From ManuscriptArithmeticDecoration Require Import SubjectTags Storage RuleStorage TagPackets TagInductionRules.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation U:=(unary TSort).
Theorem physical G W H k a x h (M:derives G(SubjectTags.model(ceiling W)H))(room:derives G(Le(node k a)W))
 (children:RuleStorage.previous G W H k a)(selected:derives G(SubjectTags.row(ceiling W)H(node k a)x h)):
 derives G(TaggerFunction.same x h(data k a)(marks k a)).
Proof. pose(p:=RuleStorage.seal _ _ _ _ _ M room children).
 exact(TaggerFunction.unique _ _ _ _ _ _ _ _ M selected(RuleStorage.present _ _ _ _ _ _ p)). Qed.
Theorem through_conversion G W H a x h y j (M:derives G(SubjectTags.model(ceiling W)H))
 (parent:derives G(SubjectTags.row(ceiling W)H(node conversion_case a)x h))(child:derives G(SubjectTags.row(ceiling W)H(a 7)y j)):
 derives G(TaggerFunction.same x h y j).
Proof. pose(old:=TaggerSplit.conversion_child G(ceiling W)H a x h M parent).
 exact(TaggerFunction.unique _ _ _ _ _ _ _ _ M old child).
Qed.
Lemma sort G e k a (raw:derives G(SignedOriginal.original e))(tags:derives G(SubjectTags.model(ceiling(e 0))(e 2)))
 (selection:derives G(SignedFamily.selected e(U k)a)):
 derives G(TaggerFunction.same(full a)(SignedFamily.marks a)(U k)zero_sort).
Proof.
 pose(tree:=and_left _ _ _ selection). pose(got:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ selection))).
 pose(canonical:=SortOccurrence.from_tree _ _ _ _ _ _ _ _ _ raw tags tree).
 exact(TaggerFunction.unique _ _ _ _ _ _ _ _ tags got(and_left _ _ _ (and_left _ _ _ canonical))).
Qed.
Theorem sort_reflexivity G e W B k A p (resources:SignedSteps.local G e B)
 (joint:derives G(TypingProgram.model(e 3)(e 5)(Succ W)(e 4)))(service:derives G(model W(e 5)(Succ W)))
 (raw:derives G(SignedOriginal.original e))(tags:derives G(SubjectTags.model(ceiling(e 0))(e 2))):
 derives G(SignedGraft.claim e B(Workspace.price B)(SignedOriginal.key 8 [e 8;e 9;U k;A]
 (SignedOriginal.label e(U k)(U k)A)[p])(U k)(U k)A).
Proof. apply(SignedReflexivity.tag8 _ _ _ _ _ _ _ resources joint service).
 intros J f mv a b size L R;rewrite ArithmeticArgumentPruning.unary_rename in L,R.
 pose proof(mv _ raw)as O;unfold SignedOriginal.original in O;rewrite model_rename in O.
 pose proof(mv _ tags)as T;rewrite TagInductionRules.model_ren in T.
 exact(transitivity _ _ _ _ (and_left _ _ _ (sort J(act(rn f)e)_ a O T L))
 (symmetry _ _ _ (and_left _ _ _ (sort J(act(rn f)e)_ b O T R)))).
Qed.
Print Assumptions physical.
Print Assumptions through_conversion.
Print Assumptions sort_reflexivity.
