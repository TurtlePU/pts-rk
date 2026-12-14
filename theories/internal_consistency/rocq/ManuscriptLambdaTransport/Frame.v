(** On the physical third-child lambda constructor, decode the extended
    depth from its guard and preserve the signed body visit. *)
From Stdlib Require Import List.
From ManuscriptSignedBinders Require Transport.
From ManuscriptAnnotatedHandlers Require Visits.
From ManuscriptAnnotatedEquality Require Fold Query Clock.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptHeightEquality Require Formation Resources.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticHornProofs ArithmeticCallSyntax
 ArithmeticHornInstanceSyntax ArithmeticModelCarrier ArithmeticNaturalFunctionality ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation t:=Query.trace.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation root:=(Transport.root false).
Local Abbreviation num e d n:=(fact(t e 1)(Succ(t e 0))Natural[d;n]).
Record data G(e a:env)p q u n z:=Frame {
 physical:Transport.inputs G false e a p q u;
 leg:Visits.leg G e(root a p q u)(a 3)(ext(a 1)(a 4))(a 7)(a 8)(a 6)q;
 decoded:derives G(num e(a 0)n); extended:derives G(num e(a 3)(Succ n));
 digit:derives G(Clock.mark(t e)(root a p q u)z);
 rw:le G z(e 3); vw:le G z(e 5)
}.
Lemma successor G e a n(w:Fold.world G e)(guards:derives G(RuleGraph.guard(e 0)(e 1)RuleGraph.lambda_eq a))
 (level:derives G(num e(a 0)n)):derives G(num e(a 3)(Succ n)).
Proof.
 pose(start:=Agreement.entry _ _ _(Fold.trace _ _ w)). pose(frame:=and_left _ _ _ start).
 pose(raw:=Resources.original _ _ (and_left _ _ _(and_right _ _ _ start))).
 pose(width:=Formation.original_width _ _ _ frame(and_left _ _ _(and_right _ _ _(and_right _ _ _ start)))).
 rewrite(Fold.source_width _ _ w),(Fold.source_table _ _ w)in guards.
 pose(copy:=fun d v=>ArithmeticModelCarrier.original_fact G(t e 20)(t e 0)(t e 21)(t e 1)Natural[d;v]
   width(and_left _ _ _ frame)raw).
 unfold RuleGraph.guard in guards.
 cbn[RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_lambda_equality
  make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas]in guards.
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in guards.
 pose(same:=ArithmeticNaturalFunctionality.natural_unique G _ _ _ _ _ raw(copy _ _(and_left _ _ _ guards))level).
 eapply two_equal;[apply eq_reflexivity|exact(ArithmeticEquality.successor _ _ _ same)|apply copy].
 let rec find h:=first[exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in find r]in find guards.
Qed.
Lemma move G J f e a p q u n z(m:mv G J f)(data0:data G e a p q u n z):
 data J(act f e)(act f a)(rn f p)(rn f q)(rn f u)(rn f n)(rn f z).
Proof.
 destruct data0 as [physical0 leg0 dn ds stage raw six]. constructor.
 - exact(Transport.move _ _ _ _ _ _ _ _ _ m physical0).
 - pose proof(Visits.move _ _ _ _ _ _ _ _ _ _ _ m leg0)as r;rewrite Transport.root_ren,ArithmeticBinaryConstructors.binary_rename in r;exact r.
 - pose proof(m _ dn)as d;rewrite fact_rename in d;exact d.
 - pose proof(m _ ds)as d;rewrite fact_rename in d;exact d.
 - pose proof(m _ stage)as d;rewrite Clock.mark_ren,Transport.root_ren in d;exact d.
 - exact(m _ raw).
 - exact(m _ six).
Qed.
Print Assumptions successor.
