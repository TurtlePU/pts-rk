(** The selected product classifier and the independently selected body
    classifier agree with the formations on the three original children. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalBinder Require Body Graft Extension Fees Physical.
From ManuscriptFaithfulBinderFunds Require Binders.
From ManuscriptFaithfulBinderUse Require Source.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptWholePair Require Walk Schema Request.
From ManuscriptTaggedProduct Require Rule6.
From ManuscriptSourceWrites Require FormationWrite.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptHeightEquality Require Resources.
From ManuscriptDomainChoice Require Domain.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticTypedSourceApplicationRules ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation t:=Schema.trace.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation op:=SubjectTags.lambda_case.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation pi:=(binary TPi).
Local Arguments SelectedNode.raw_root {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.original_judgment {G W R V H p d C s T x l k a b}.
Section Node.
Context {G e c v a b}(world:Schema.world G e)(asked:derives G(Request.inputs(t e)(e 1)c v))
 (site:Walk.site G e c v op a b).
Let node:=ManuscriptFinalBinder.Physical.from_site _ _ _ _ false a b world asked site.
Let guards:=ManuscriptLookupPhysical.Physical.from_guards _ _ _ _ (Binders.guard _ _ _ _ _(Source.guard node)).
Let entry:=Agreement.entry _ _ _ world.
Let copy:=fun op xs=>ArithmeticModelCarrier.original_fact G(t e 20)(t e 0)(t e 21)(t e 1)op xs(Fees.width world)
 (and_left _ _ _(and_left _ _ _ entry))(Resources.original _ _ (and_left _ _ _(and_right _ _ _ entry))).
Definition family B bh:=Domain.rows(t e)(e 1)(a 3)(ext(a 1)(a 4))(a 5)(a 8)(b 9)B bh(a 10).
Lemma parent B bh S0 level rank (fam:derives G(family B bh))
 (mid:derives G(model(it 512(t e 20))S0(Succ(it 512(t e 20)))))
 (maximum:derives G(fact S0(Succ(it 512(t e 20))) Maximum[Succ(a 9);a 10;level]))
 (number:derives G(fact S0(Succ(it 512(t e 20))) Natural[rank;level])):
 derives G(And(Eq(TypingProgram.prod(a 7)(a 8)(b 11)B)(v 9))(Eq level(v 10))).
Proof.
 pose(bound:=left_equality _ _ _ _(symmetry _ _ _(SelectedNode.raw_root site))(Fees.horizon world asked)).
 pose(sel:=Graft.at_children G(t e)(e 1)a(b 8)(b 9)(b 10)(b 11)(b 12)B bh S0 level rank world bound
  (Source.parent node)(Source.guard node)(Extension.chosen _ _ _ _ false a b world asked site)fam mid maximum number).
 pose proof(SelectedNode.original_judgment site)as eq;rewrite SelectedNode.judgment in eq.
 destruct(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ eq)as [d [ctx [_ target]]].
 pose(cf:=Request.formation _ _ _ _ (and_left _ _ _(and_right _ _ _ asked))).
 pose(actual:=Rule6.select_at _ _ _ _ _ _ _ _ _ _ _ _ cf (symmetry _ _ _ d)(symmetry _ _ _ ctx)
   (symmetry _ _ _ target)(eq_reflexivity _ _)).
 exact(FormationChoice.compare _ _ _ _ _ _ _ _ _ _ (a 2) world(copy _ _ (fst guards))sel actual).
Qed.

Lemma body z u q B bh (port:Body.live G e v a b z u q)(fam:derives G(family B bh)):
 derives G(CertificateLabels.paired(v 19)(v 20)(v 17)(v 18)(Succ(a 2))(ext(v 7)(b 11))
 (ext(v 8)(a 9))q(b 13)(b 14)B(a 10)).
Proof.
 pose(sel:=Body.chosen port).
 pose(top:=Body.child_cap _ _ _ _ _ _ 2 ltac:(cbn;lia) world asked site).
 pose(left:=FormationChoice.Select G(t e)(e 1)(a 3)(ext(a 1)(a 4))(a 5)(u 2)(u 4)(u 1)(u 0)(u 3)(u 5)
    (and_left _ _ _ sel)(and_left _ _ _(and_right _ _ _ sel))
    (transitive _ _ _ _(and_right _ _ _(and_right _ _ _ sel))top)).
 pose(eq:=FormationChoice.compare _ _ _ _ _ _ _ _ _ _ (Succ(a 2)) world
  (copy _ _ (fst(snd(snd(snd(snd guards))))))left(Domain.selection _ _ _ _ _ _ _ _ _ _ _ fam)).
 exact(FormationWrite.at_equal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ eq)(and_right _ _ _ eq)(Body.paired port)).
Qed.
End Node.
Print Assumptions parent.
Print Assumptions body.
