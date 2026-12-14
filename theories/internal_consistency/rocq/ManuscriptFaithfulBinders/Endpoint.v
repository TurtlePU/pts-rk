(** Faithful context extension at the actual original product or lambda.
    The first child forms the declaration. Its position in this binder pays
    for both the prefix search and the shift of the chosen annotation. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning.
From ManuscriptFaithfulBinderFunds Require Binders.
From ManuscriptFaithfulBinders Require First Opening Assemble.
From ManuscriptFaithfulBinderWrites Require Write.
From ManuscriptFaithfulExtension Require Site.
From ManuscriptFaithfulMeasured Require Contract.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptLookupExtension Require Extension.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptShiftChoice Require Grade.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation old e op xs:=(fact(e 21)(Succ(e 20))op xs).

Theorem at_node G k t tags a c tail W P V K D E A g b (world:Agreement.trace G t tags)
 (parent:derives G(old t Tree[Binders.parent k a c tail;RuleGraph.label(Binders.rule k)a]))
 (occ:derives G(PhysicalOccurrence.occurs(t 20)(t 8)(Binders.parent k a c tail)))
 (guard:derives G(RuleGraph.guard(t 20)(t 21)(Binders.rule k)a))
 (decl:derives G(old t Tree[c;Physical.declaration(Binders.frame k a)]))
 (dst:Site.receiver G t W P V K D E A g b)
 (prefix:derives G(Contract.context t tags(t 20)(t 21)W P V K(a 0)(a 1)D E))
 (enter:FormationChoice.selected G t tags(a 0)(a 1)(a 4) A g):
 derives G(Contract.context t tags(t 20)(t 21)W P V K(a 3)(ext(a 1)(a 4))(ext D A)(ext E g)).
Proof.
 pose(cap:=Binders.hcap G t k a c tail (Agreement.entry _ _ _ world)parent occ).
 set(j:=RuleGraph.label(Binders.rule k)a)in *.
 assert(repr:Binders.parent k a c tail=First.node j(Binders.tag k)(Binders.registers k a)c(codes tail))by(destruct k;reflexivity).
 clearbody cap. rewrite repr in parent,occ.
 pose(space:=First.space G t tags j(Binders.tag k)(Binders.registers k a)c(codes tail)world parent occ).
 pose(frame:=Opening.Frame G t tags(Binders.frame k a)c world(Binders.guard _ _ _ _ _ guard)decl space cap).
 pose(writes:=Write.Inputs G t tags(t 20)(t 21)W P V K(a 0)(a 1)(a 4)D E A g b world dst prefix enter).
 eapply(Assemble.install G t tags(Binders.frame k a)c W P V K D E A g b frame writes).
 intros J f m i X lookup.
 pose proof(m _ parent)as tree;rewrite fact_rename in tree;cbn [map]in tree;rewrite First.node_ren in tree.
 pose proof(m _ occ)as hit;rewrite PhysicalOccurrence.occurs_ren,First.node_ren in hit.
 pose proof(m _ decl)as child;rewrite fact_rename in child;cbn [map]in child;rewrite Extension.decl_ren in child.
 exact(First.prior J(act f t)(rn f tags)(rn f j)(rn f(Binders.tag k))(rn f(Binders.registers k a))(rn f c)
   (rn f(codes tail))(Grade.trace_move _ _ _ _ _ m world)tree hit(act f(Binders.frame k a))i X child lookup).
Qed.
Print Assumptions at_node.
