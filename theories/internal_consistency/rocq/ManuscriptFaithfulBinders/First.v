(** The domain is the first child of either original binder. Its own trace
    digit funds lookup in the prefix and weakening into the enclosing digit. *)
From Stdlib Require Import List.
From SourceInduction Require Import Assembler.
From ManuscriptLookupCaller Require Funding.
From ManuscriptLookupInduction Require Funding.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptLookupExtension Require Extension.
From ManuscriptFaithfulPrefix Require Stage Funds Board Endpoint Offer.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticCallSyntax ArithmeticTermTowerBounds ArithmeticArgumentPruning.
Import ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction ArithmeticTreeCodes.ArithmeticTreeCodes ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sched:=ManuscriptLookupCaller.Funding.schedule.
Local Abbreviation req:=PacketSchedule.request.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation old e op xs:=(fact(e 21)(Succ(e 20))op xs).
Definition node j tag regs c tail:=pair_term j(pair_term(pair_term tag regs)(pair_term c tail)).
Lemma node_ren j tag regs c tail f:rn f(node j tag regs c tail)=node(rn f j)(rn f tag)(rn f regs)(rn f c)(rn f tail).
Proof. unfold node;rewrite !ArithmeticCallSyntax.pair_rename;reflexivity. Qed.

Section Parent.
Context G (e:env) (tags j tag regs c tail:term) (world:Agreement.trace G e tags).
Let key:=node j tag regs c tail.
Context (parent:derives G(old e Tree[key;j])) (occ:derives G(PhysicalOccurrence.occurs(e 20)(e 8)key)).

Local Lemma at_digit Z (use:forall J f,mv G J f->forall bits len idx q,
 derives J(req 814(sched(act f e))(rn f c)bits len idx q)->
 derives J(Le(rn f(e 20))q)->derives J(Le(it ManuscriptWeakPrice.Price.scope_levels q)(rn f(e 0)))->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ManuscriptLookupCaller.Funding.from_occurrence _ _ _ _ _ (Agreement.entry _ _ _ world)parent occ).
 intros J f m bits len F. pose proof(ManuscriptLookupCaller.Funding.request F)as req0;unfold key in req0;rewrite node_ren in req0.
 eapply(ManuscriptLookupInduction.Funding.first J(sched(act f e)) _ (rn f j)(rn f tag)(rn f regs)(rn f c)(rn f tail)
 bits len _ _ _ (ManuscriptLookupCaller.Funding.original F)(ManuscriptLookupCaller.Funding.segment F)(eq_reflexivity _ _)req0).
 intros I g mg b l i q r _ small fee;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 set(u:=fun k=>g(f k)).
 assert(mu:mv G I u)by(intros A v;unfold u;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(mg _ (m _ v))).
 change(derives I(And(SourceLengths.binary_row(rn g(rn f(e 20)))(rn g(rn f(e 21)))(rn g(rn f c))b l)
 (And(Le(SourceLengths.index 814(rn g(rn f(e 15)))l)i)
 (And(Le i(rn g(rn f(e 11))))(ArithmeticBoundedDigits.digitF(rn g(rn f(e 14)))(rn g(rn f(e 13)))i q)))))in r.
 repeat rewrite ArithmeticEquality.rename_term_comp in r.
 apply(use I u mu b l i q r);[change(derives I(Le(rn g(rn f(e 20)))q))in small|
 change(derives I(Le(it ManuscriptWeakPrice.Price.scope_levels q)(rn g(rn f(e 0)))))in fee];
 first[rewrite ArithmeticEquality.rename_term_comp in small;exact small|rewrite ArithmeticEquality.rename_term_comp in fee;exact fee].
Qed.

Theorem space:derives G(Le(it ManuscriptShiftFunding.Price.levels(e 20))(e 0)).
Proof.
 apply at_digit;intros J f m b l i q r small fee;cbn [rename_formula];rewrite ArithmeticTermTowerBounds.iterate_rename.
 exact(transitive _ _ _ _(ArithmeticTermTowerBounds.monotone _ _ _ _ small)
 (transitive _ _ _ _(ArithmeticTermTowerBounds.height_monotone _ _ Funds.shift_fee J q)fee)).
Qed.

Theorem prior (a:env) k X (decl:derives G(old e Tree[c;Physical.declaration a]))(lookup:derives G(old e Lookup[a 1;k;X])):
 derives G(Offer.result e tags(a 0)(a 1)X c).
Proof.
 apply(Endpoint.from_stage _ _ _ _ _ _ _ world).
 apply at_digit;intros J f m b l i q r small fee;rewrite Stage.moved.
 pose(entry:=Agreement.entry _ _ _ world).
 pose proof(m _ (and_left _ _ _(and_left _ _ _ entry)))as raw;rewrite model_rename in raw.
 pose proof(m _ entry)as moved;rewrite TraceEntry.entry_ren in moved.
 pose(fields:=and_right _ _ _(and_right _ _ _(and_left _ _ _ moved))).
 pose(start:=and_right _ _ _ fields).
 assert(segment:derives J(PacketSchedule.frame(sched(act f e)))).
 { exact(and_intro _ _ _ (and_left _ _ _ fields)(and_intro _ _ _ (and_left _ _ _ start)(and_left _ _ _(and_right _ _ _ start)))). }
 pose proof(m _ decl)as tree;rewrite fact_rename in tree;cbn [map]in tree;rewrite Extension.decl_ren in tree.
 pose proof(m _ lookup)as hit;rewrite fact_rename in hit;cbn [map]in hit.
 exact(Board.cheapest J(act f e)(act f a)(rn f c)(rn f k)(rn f X)b l i q raw segment tree hit r fee).
Qed.
End Parent.
Print Assumptions space.
Print Assumptions prior.
