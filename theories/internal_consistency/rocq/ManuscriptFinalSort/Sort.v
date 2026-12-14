(** Write the six-rule sort certificate at the independently chosen
    classifier. The selected original context proof pays for its comparison. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalSort Require Universe.
From ManuscriptWholePair Require Walk Schema Request IndexLeaf Children.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptHeightEquality Require Formation Resources.
From ManuscriptSourceTyping Require PhysicalWrites FormationSites Faithful.
From ManuscriptArithmeticDecoration Require RuleStorage SubjectTags Storage.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules ArithmeticModelCarrier
 ArithmeticCallArguments ArithmeticCallCongruence ArithmeticFactTransport ArithmeticCallSyntax ArithmeticTermTowerBounds
 ArithmeticHornInstanceSyntax ArithmeticHornProofs ArithmeticCheckerRules ArithmeticClauseInvariant.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation t:=Schema.trace.
Local Abbreviation U:=(unary TSort).
Local Abbreviation rr W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Arguments SelectedNode.original_judgment {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.params {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.full {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.labels {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.children {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.root {G W R V H p d C s T x l k a b}.
Lemma original G W R a (guard:derives G(FormationSites.premises W R ArithmeticCheckerRules.rule_sort a)):
 derives G(And(rr W R Natural[a 0;a 2])(And(rr W R Context[a 2;a 1])(rr W R Natural[a 4;a 5]))).
Proof.
 unfold FormationSites.premises in guard;cbv beta iota zeta delta [ArithmeticCheckerRules.rule_sort
 ArithmeticHornProofs.premises make map ArithmeticClauseInvariant.values ArithmeticClauseInvariant.formulas]in guard.
 rewrite !ArithmeticCallSyntax.invoke_subst,!ArithmeticHornInstanceSyntax.predicate_inst in guard.
 exact(and_intro _ _ _ (and_left _ _ _ guard)(and_intro _ _ _ (and_left _ _ _(and_right _ _ _ guard))
  (and_left _ _ _(and_right _ _ _(and_right _ _ _ guard))))).
Qed.
Theorem write:Walk.writer SubjectTags.sort_case.
Proof.
 intros G e c v a b world inputs site calls.
 pose(entry:=Agreement.entry _ _ _ world).
 pose(small:=and_left _ _ _(and_left _ _ _ entry)).
 pose(oldwidth:=Formation.original_width _ _ _ (and_left _ _ _ entry)(and_left _ _ _(and_right _ _ _(and_right _ _ _ entry)))).
 pose(src:=and_left _ _ _ inputs). pose(tree:=and_left _ _ _ src). pose(occ:=and_left _ _ _(and_right _ _ _ src)).
 pose(loc:=Children.at_slot G(t e 20)(t e 8)c SubjectTags.sort_case b 0 ltac:(cbn;lia)(SelectedNode.root site)(occ,Payment.within _ _ _ _ _ 0 tree)).
 pose(cmax:=PhysicalOccurrence.below_root _ _ _ _
   (Payment.within _ _ _ _ _ 0(and_right _ _ _(and_left _ _ _(and_right _ _ _(and_left _ _ _ entry)))))
   (Payment.within _ _ _ _ _ 0 tree)occ).
 pose(guard:=original _ _ _ _ (SelectedNode.premises site)).
 pose(num:=and_right _ _ _(and_right _ _ _ guard)).
 pose(canon:=Universe.canonical _ _ (a 0)(a 1)(a 2)(nc 0)Zero (SelectedNode.subtree SubjectTags.sort_case b 0)
  entry(and_left _ _ _ guard)(and_left _ _ _(and_right _ _ _ guard))(inr(eq_refl,eq_refl))
  (SelectedNode.children site 0 ltac:(cbn;lia))(transitive _ _ _ _ (and_right _ _ _ loc)cmax)).
 pose(fields:=SelectedNode.original_judgment site). rewrite SelectedNode.judgment in fields.
 destruct(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ fields)as [dd [cc [ss cls]]].
 pose(other:=and_right _ _ _ inputs). pose(chosen:=and_left _ _ _ other).
 pose(rest:=and_right _ _ _ other). pose(prefix:=and_left _ _ _ rest).
 pose(bank:=and_left _ _ _(and_right _ _ _ rest)). pose(fees:=and_right _ _ _(and_right _ _ _ rest)).
 pose(caps:=and_right _ _ _ fees). pose(base:=and_left _ _ _ caps).
 pose(Dcap:=and_left _ _ _(and_right _ _ _ caps)). pose(Ecap:=and_left _ _ _(and_right _ _ _(and_right _ _ _ caps))).
 pose(widths:=and_right _ _ _(and_right _ _ _(and_right _ _ _ caps))).
 pose(rawinc:=transitive _ _ _ _ oldwidth(and_left _ _ _ widths)).
 pose(fee:=and_left _ _ _(and_right _ _ _ widths)). pose(sizes:=and_right _ _ _(and_right _ _ _ widths)).
 pose(Wcap:=transitive _ _ _ _ oldwidth(transitive _ _ _ _ (RuleStorage.carrier G(t e 0))base)).
 pose(raw:=Resources.original _ _ (and_left _ _ _(and_right _ _ _ entry))).
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact G(t e 20)(t e 0)(t e 21)(t e 1)op xs oldwidth small raw).
 pose(cf:=and_left _ _ _ chosen). pose(formation:=and_left _ _ _ cf).
 assert(align:derives G(Eq(tj(v 0)(v 1)(v 3)(U(v 11)))(tj(a 0)(a 1)(U(nc 0))(U(v 11))))).
 { eapply ArithmeticTypedSourceApplicationRules.tj_equal;first[apply symmetry;exact dd|apply symmetry;exact cc|apply symmetry;exact cls|apply eq_reflexivity]. }
 pose(ch:=FormationChoice.Select G(t e)(e 1)(a 0)(a 1)(U(nc 0))(v 9)(v 10)(v 12)(v 11)(v 13)(v 14)
  (and_intro _ _ _(two_equal _ _ _ _ _ _ _ _(eq_reflexivity _ _)align formation)(and_right _ _ _ cf))
  (and_left _ _ _(and_right _ _ _ chosen))(and_right _ _ _(and_right _ _ _ chosen))).
 pose(ag:=Universe.compare G(t e)(e 1)(a 0)(a 1)(nc 0)(v 10)(v 9)(a 2) world(copy _ _ (and_left _ _ _ guard))ch canon).
 pose(code:=transitive _ _ _ _ (Payment.within _ _ _ _ _ 0 num)Wcap).
 pose(k:=IndexLeaf.key CSort(a 4)).
 apply(Request.put G v k(transitive _ _ _ _ (IndexLeaf.price G CSort(a 4)(v 21)(or_intror eq_refl)code)fee)).
 pose(r:=fun i=>nth i[v 6;v 7;v 8;a 4;a 5]Zero).
 assert(regs:forall i,le G(r i)(v 21)).
 { intros [|[|[|[|[|i]]]]];first[exact Dcap|exact Ecap|exact code|
    exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1(and_left _ _ _ prefix))Wcap)|
    exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 num)Wcap)|destruct i;apply zero]. }
 pose(post:=PhysicalWrites.write G(v 21)(v 15)(v 16)(v 17)(v 18)(v 19)(v 20) SubjectTags.sort_case r Zero Zero
  (and_left _ _ _(and_right _ _ _ bank))(and_right _ _ _(and_right _ _ _ bank))
  (transitive _ _ _ _ fee(and_left _ _ _ sizes))(transitive _ _ _ _ fee(and_right _ _ _ sizes))
  regs(zero _ _)(zero _ _)
  (and_intro _ _ _(and_left _ _ _(and_right _ _ _ prefix))(eq_reflexivity _ _))
  (and_intro _ _ _(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ rawinc small(and_left _ _ _ bank)num)(eq_reflexivity _ _))(eq_reflexivity _ _)).
 assert(index:derives G(Eq(U(a 4))(U(b 3)))).
 { apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact(symmetry _ _ _(SelectedNode.params site 2 ltac:(cbn;lia)))]. }
 apply and_intro.
 - eapply(ArithmeticFactTransport.transport _ _ _ Rule [v 6;v 7;v 8;k;U(a 4);U(nc 0);Zero] _);
   [repeat split;first[apply eq_reflexivity|exact(transitivity _ _ _ _ index(SelectedNode.full site))|exact(symmetry _ _ _(and_left _ _ _ ag))|exact(symmetry _ _ _(and_right _ _ _ ag))|exact tt]|exact(and_left _ _ _ post)].
 - eapply two_equal;[apply eq_reflexivity|exact(SelectedNode.labels site)|exact(and_right _ _ _ post)].
Qed.
Print Assumptions write.
