(** Independent formations of one written classifier agree both on its
    full decoration and on its decoded grade. The same comparison yields
    both equalities used to retype a physical six-rule certificate. *)
From Stdlib Require Import List.
From ManuscriptComparisonCases Require Comparison PairLevel CaseContext.
From ManuscriptSourceStageTyping Require ProductFormation SortSites ScopedSorts.
From ManuscriptGeneratedComparison Require Conversion.
From ManuscriptFormationHeight Require Depth.
From ManuscriptHeightEquality Require Resources.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptUntaggedEquality Require Occurrence Sites ProjectionModels StagePacket.
From ManuscriptObservationCost Require Payment.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning ArithmeticNaturalFunctionality
 ArithmeticWorkerBodyEnvironment ArithmeticSuccessorDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation U:=TypingProgram.sort.
Local Abbreviation row e op xs:=(fact(e 1)(Succ(e 0))op xs).
Local Abbreviation tag e H p x l:=(SubjectTags.row(Storage.ceiling(e 0))H p x l).
Lemma named G e z n a b (tables:derives G(Sites.tables e))(rw:derives G(Le(e 2)z))(sw:derives G(Le(e 4)z))
 (packet:derives G(StagePacket.packet e z n(U a)(U b)))
 (lhs:derives G(ScopedSorts.choice e n(U a)))(rhs:derives G(ScopedSorts.choice e n(U b))):derives G(Eq a b).
Proof.
 eapply(ProjectionModels.allocate G z);intros J f X Y M P V m fund _ _.
 pose proof(m _ tables)as T;rewrite Sites.tables_ren in T.
 pose proof(m _ packet)as signed;rewrite StagePacket.packet_ren in signed.
 pose proof(m _ lhs)as A;pose proof(m _ rhs)as B;rewrite ScopedSorts.moved in A,B.
 unfold U in signed,A,B;rewrite !ArithmeticArgumentPruning.unary_rename in signed,A,B.
 exact(ScopedSorts.from_choices _ _ _ _ _ _ _ T fund(reflexive _ _)(reflexive _ _)(m _ rw)(m _ sw)signed A B).
Qed.
Theorem from_formations G e tags h k z p q d C T a b n x l y j g g'
 (models:derives G(PairLevel.resources e tags))(span:derives G(Le(Conversion.index e(Add h k))(e 11)))
 (paid:derives G(Le z(e 12)))(digit:derives G(Conversion.target e(Add h k)z))
 (hp:derives G(Depth.tree(e 18)(e 19)p h))(hq:derives G(Depth.tree(e 18)(e 19)q k))
 (lhs:derives G(row e Tree[p;tj d C T(U a)]))(rhs:derives G(row e Tree[q;tj d C T(U b)]))
 (depth:derives G(row e Natural[d;n]))(L:derives G(tag e tags p x l))(R:derives G(tag e tags q y j))
 (one:derives G(row e Natural[a;g]))(two:derives G(row e Natural[b;g'])):
 derives G(And(Eq x y)(And(Eq a b)(Eq g g'))).
Proof.
 pose(comparison:=Comparison.from_trees G e tags h k z p q d C T(U a)(U b)x l y j n
  models span paid digit hp hq lhs rhs depth L R).
 pose(env:=and_left _ _ _ models). pose(old:=Resources.original _ _ env).
 pose(fixed:=Resources.fixed _ _ env). pose(tables:=and_left _ _ _(and_left _ _ _ fixed)).
 pose(rooms:=and_right _ _ _(and_right _ _ _ models)). pose(rw:=and_left _ _ _ rooms). pose(sw:=and_right _ _ _ rooms).
 pose(indices:=fun (c t l0:term)(tree:derives G(row e Tree[c;tj d C T(U t)]))(grade:derives G(row e Natural[t;l0]))=>
  SortSites.from_number G(e 0)(e 1)(e 2)(e 3)(e 4)(e 5)(e 6)n t l0 old tables rw sw
  (successor_right _ _ _ (Payment.within _ _ _ _ _ 1 depth))(ProductFormation.classifier_bound _ _ _ _ _ _ _ _ tree)grade).
 pose(initial:=and_right _ _ _ fixed). pose(fit:=and_right _ _ _ initial).
 pose(ends:=ArithmeticWorkerBodyEnvironment.digit_order _ _ _ _ _ _ _ _ _(Resources.tower _ _ env)
  (Conversion.ordered G e Zero(Add h k)(zero _ _))span(and_left _ _ _ initial)digit).
 pose(W:=transitive _ _ _ _ (and_left _ _ _(and_right _ _ _(and_right _ _ _ fit)))ends).
 pose(S:=Conversion.six_bound G e(Add h k)z env span digit).
 pose(equal:=named _ _ _ _ _ _ tables W S(and_right _ _ _ comparison)(indices p a g lhs one)(indices q b g' rhs two)).
 exact(and_intro _ _ _ (and_left _ _ _ comparison)(and_intro _ _ _ equal
  (ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ old(two_equal _ _ _ _ _ _ _ _ equal(eq_reflexivity _ _)one)two))).
Qed.
Print Assumptions from_formations.
