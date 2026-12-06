(** The extension's real first-child request leaves the full shift bill
    above the original carrier, independently of any lookup query. *)
From SourceInduction Require Import Assembler.
From ManuscriptLookupCaller Require Funding.
From ManuscriptLookupExtension Require Step.
From ManuscriptLookupInduction Require Funding.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptHeightEquality Require TraceEntry.
From ManuscriptShiftFunding Require Price.
From ManuscriptWeakPrice Require Focus.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Lemma shift_fee:ManuscriptShiftFunding.Price.levels<=ManuscriptWeakPrice.Price.scope_levels.
Proof. change(Price.levels<=3364);pose proof Price.room;lia. Qed.
Theorem root G (e a:env)c (entry:derives G(TraceEntry.entry e))
 (parent:derives G(fact(e 21)(Succ(e 20))Tree[Step.parent a c;RuleGraph.label RuleGraph.extend a]))
 (occ:derives G(PhysicalOccurrence.occurs(e 20)(e 8)(Step.parent a c))):
 derives G(Le(it Price.levels(e 20))(e 0)).
Proof.
 eapply(ManuscriptLookupCaller.Funding.from_occurrence _ _ _ _ _ entry parent occ);intros J f m bits L F;
 cbn [rename_formula];rewrite ArithmeticTermTowerBounds.iterate_rename.
 pose proof(ManuscriptLookupCaller.Funding.request F)as req;rewrite Step.parent_ren in req.
 set(a':=act f a);set(e':=act f e);set(c':=rn f c).
 eapply(Funding.first J(ManuscriptLookupCaller.Funding.schedule e')(Step.parent a' c')
 (RuleGraph.label RuleGraph.extend a')(nc 1)(codes [a' 0;a' 1;a' 4;a' 5])c'(codes [])bits L _ _ _
 (ManuscriptLookupCaller.Funding.original F)(ManuscriptLookupCaller.Funding.segment F)(eq_reflexivity _ _)req).
 intros I g more b len idx z request _ grow fee;cbn [rename_formula];rewrite ArithmeticTermTowerBounds.iterate_rename.
 eapply transitive;[exact(ArithmeticTermTowerBounds.monotone Price.levels _ _ _ grow)|].
 exact(transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone _ _ shift_fee I z)fee).
Qed.
Print Assumptions root.
