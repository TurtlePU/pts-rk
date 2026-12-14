(** The old sort code is fixed by the subject Substitute row of the actual
    visit. This works also at the initial, untaped codomain request. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticOperationLeaves ArithmeticPairDeductions
 ArithmeticTypedSourceApplicationRules ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning.
From ManuscriptFullCutWalk Require Site.
From ManuscriptFundedVisit Require Visit.
From ManuscriptFundedReplay Require Inputs.
From ManuscriptFundedStructural Require Visible.
From ManuscriptFormationGraph Require CutClause RuleGraph TaggedReplay CutBranches.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Theorem issued G X e v s a ps b (D:ManuscriptFullCutWalk.Site.site G X true e v s RuleGraph.sort a ps)
 (fresh:derives G(Eq(RuleGraph.label RuleGraph.sort b)(v 3))):
 derives G(Eq(a 4)(b 4)).
Proof.
 eapply(Inputs.read G e _ (and_right _ _ _(and_right _ _ _(ManuscriptFullCutWalk.Site.ambient D)))).
 intros J f m n g roots.
 pose(site:=ManuscriptFullCutWalk.Site.move _ _ _ _ _ _ _ _ _ _ _ m D).
 pose proof(m _ fresh)as head;cbn [rename_formula]in head;rewrite CutClause.label_ren in head.
 eapply(Visit.at_label J true _ _ _ n g RuleGraph.sort _ _ (ManuscriptFullCutWalk.Site.setup site)(and_left _ _ _(ManuscriptFullCutWalk.Site.ambient site))
 (ManuscriptFullCutWalk.Site.ready site)roots(ManuscriptFullCutWalk.Site.label site)).
 intros I l mv tape w h fits trace syn dn ctx.
 pose proof(mv _ head)as hh;cbn[rename_formula]in hh;rewrite CutClause.label_ren in hh.
 pose(ds:=ManuscriptFullCutWalk.Site.move _ _ _ _ _ _ _ _ _ _ _ mv site).
 pose(md:=and_left _ _ _(and_left _ _ _(ManuscriptFullCutWalk.Site.setup ds))).
 pose(parts:=Visible.typed _ true _ _ _ _ _ _ _ syn).
 pose(ys:=and_right _ _ _(and_right _ _ _ parts)).
 pose(same:=ArithmeticEquality.transitivity _ _ _ _ hh(and_left _ _ _ ys)).
 pose(field:=fst(snd(snd(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ same)))).
 pose(copied:=ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ md(and_left _ _ _(and_right _ _ _ ys))).
 apply ArithmeticEquality.symmetry.
 exact(ArithmeticPairDeductions.second _ _ _ _ _(ArithmeticEquality.transitivity _ _ _ _ field copied)).
Qed.
Print Assumptions issued.
