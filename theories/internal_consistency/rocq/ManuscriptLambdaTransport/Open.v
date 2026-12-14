(** Present the selected body at the actual depth code of equality slot one. *)
From Stdlib Require Import List.
From ManuscriptLambdaTransport Require Parts Body.
From ManuscriptSignedApplication Require Site.
From ManuscriptAnnotatedEquality Require Query Fold.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptHeightEquality Require Resources.
From ManuscriptGeneratedComparison Require ApplicationStep.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticNaturalFunctionality ArithmeticNaturalInjectivity ArithmeticBinaryConstructors ArithmeticDomainSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation t:=Query.trace.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation occ G e d C s x:=(Agreement.occurrence G(t e)(e 2)d C s x).
Local Abbreviation num e d n:=(fact(t e 1)(Succ(t e 0))Natural[d;n]).
Theorem body G e d C ds n A b X Z(w:Fold.world G e)(dep:derives G(num e d n))
 (next:derives G(num e ds(Succ n)))(whole:occ G e d C(lam A b)X)
 (use:forall J f,mv G J f->forall domain full,
  occ J(act f e)(rn f ds)(ext(rn f C)(rn f A))(rn f b)full->
  derives J(Eq(lam domain full)(rn f X))->derives J(rename_formula f Z)):derives G Z.
Proof.
 destruct whole as [c T l h tr tag dm pay].
 pose(trace:=Fold.trace _ _ w). pose(fixed:=and_left _ _ _(and_right _ _ _(Agreement.entry _ _ _ trace))).
 pose(raw:=Resources.original _ _ fixed).
 pose(inv:=Body.from_tree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ raw(Agreement.tagger _ _ _ trace)(Resources.depth _ _ fixed)tr tag dm pay).
 eapply(ManuscriptLambdaTransport.Parts.read _ _ _ inv);intros J f m v parts.
 pose(one:=and_left _ _ _ parts). pose(tail:=and_right _ _ _ parts). pose(E:=and_left _ _ _ tail).
 pose(N:=and_left _ _ _(and_right _ _ _ tail)). pose(shape:=and_right _ _ _(and_right _ _ _ tail)).
 pose proof(m _ dep)as dep0;pose proof(m _ next)as nxt;rewrite fact_rename in dep0,nxt.
 pose proof(m _ raw)as src;rewrite model_rename in src.
 pose(n_equal:=ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ src E dep0).
 pose(d_equal:=ArithmeticNaturalInjectivity.natural_injective _ _ _ _ _ _ src
    (two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(ArithmeticEquality.successor _ _ _ n_equal)N)nxt).
 assert(ready:derives J(Site.loose(act f e)(rn f ds)(ext(rn f C)(rn f A))(rn f b)(v 0)(v 1)(v 2)(v 3))).
 { apply and_intro;[|exact(and_right _ _ _ one)].
   eapply ApplicationStep.aligned;[exact(and_left _ _ _ one)|exact d_equal|apply eq_reflexivity|apply eq_reflexivity]. }
 eapply(Site.choose _ _ _ _ _ _ _ _ _ _ ready);intros I g u selected.
 rewrite ArithmeticDomainSyntax.rename_formula_comp. pose(fg:=fun i=>g(f i)).
 assert(both:mv G I fg)by(intros F H;pose proof(u _ (m _ H))as v0;rewrite ArithmeticDomainSyntax.rename_formula_comp in v0;exact v0).
 apply(use I fg both (rn g(v 4))(rn g(v 2))).
 - destruct selected as [key cls marks height src0 tag0 dim0 cost0].
   refine(Agreement.Occurrence I _ _ _ _ _ _ key cls marks height _ _ _ _).
   + unfold Query.trace,act,fg in *;cbv beta in src0|-*.
     rewrite ArithmeticBinaryConstructors.binary_rename in src0;repeat rewrite ArithmeticEquality.rename_term_comp in src0;exact src0.
   + unfold Query.trace,act,fg in *;cbv beta in tag0|-*;repeat rewrite ArithmeticEquality.rename_term_comp in tag0;exact tag0.
   + unfold Query.trace,act,fg in *;cbv beta in dim0|-*;repeat rewrite ArithmeticEquality.rename_term_comp in dim0;exact dim0.
   + unfold Query.trace,act,fg in *;cbv beta in cost0|-*;repeat rewrite ArithmeticEquality.rename_term_comp in cost0;exact cost0.
 - pose proof(u _ shape)as h0;change(derives I(Eq(rn g(lam(v 4)(v 2)))(rn g(rn f X))))in h0.
   rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticEquality.rename_term_comp in h0;exact h0.
Qed.
Print Assumptions body.
