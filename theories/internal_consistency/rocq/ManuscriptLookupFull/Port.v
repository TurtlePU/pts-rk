(** Four-block publication with the full tagger evidence retained. *)
From SourceInduction Require Import SourceLengths.
From ManuscriptStandaloneWeak Require Input Site Lookup.
From ManuscriptLookupPrice Require Schedule.
From ManuscriptLookupPublish Require Cost Publish.
From ManuscriptLookupFull Require Rows Extension.
From ManuscriptFormationHeight Require Depth.
From ManuscriptFundedBoard Require Board.
From ManuscriptFormationOperator Require Reserve.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation U:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation row q R op xs:=(fact R(Succ q)op xs).
Definition receiver q a:=Board.Q(Cost.donor q(Schedule.depth q))(Site.height a).
Definition height_width q a:=Board.V(Cost.donor q(Schedule.depth q))(Site.height a).
Definition result q a Y g parent out:=And(Le(Cost.bill q(Schedule.depth q)(Site.height a))out)
 (Extension.result(receiver q a)(height_width q a)(tj(a 3)(ext(a 1)(a 4))Y(U g))parent).
Lemma small q a Y g parent out:bounded(result q a Y g parent out).
Proof. apply bounded_and;[constructor|apply Extension.small]. Qed.
Theorem publish G q R H a X g Y parent out (b:=Lookup.at_sort a X g)
 (source:Input.source G q R(Schedule.depth q)H b)(clock:le G(Site.height a)parent)(fee:le G(it Schedule.levels q)out)
 (receipt:derives G(Lookup.result q(Schedule.depth q)b Y)):derives G(result q a Y g parent out).
Proof.
 apply and_intro;[exact(Schedule.paid _ _ _ _ _ _ source fee)|].
 exact(Extension.from_receipt G (receiver q a)(height_width q a)(a 3)(ext(a 1)(a 4))Y(U g)(Site.height a)parent
  (reflexive _ _) clock receipt).
Qed.
Theorem newest G q R H a g Y parent out (b:=Lookup.at_sort a(a 4)g)
 (source:Input.source G q R(Schedule.depth q)H b)(raw:derives G(model q R(Succ q)))(dim:derives G(Depth.model(Schedule.depth q)H))
 (look:derives G(row q R Lookup[ext(a 1)(a 4);Zero;Y]))(clock:le G(Site.height a)parent)(fee:le G(it Schedule.levels q)out):
 derives G(result q a Y g parent out).
Proof. exact(publish _ _ _ _ a _ _ _ _ _ source clock fee(Lookup.newest _ _ _ _ _ a g Y source raw dim look)). Qed.
Theorem older G q R H a i X Y g parent out (b:=Lookup.at_sort a X g)
 (source:Input.source G q R(Schedule.depth q)H b)(raw:derives G(model q R(Succ q)))(dim:derives G(Depth.model(Schedule.depth q)H))
 (prev:derives G(row q R Lookup[a 1;i;X]))(look:derives G(row q R Lookup[ext(a 1)(a 4);Succ i;Y]))
 (clock:le G(Site.height a)parent)(fee:le G(it Schedule.levels q)out):derives G(result q a Y g parent out).
Proof. exact(publish _ _ _ _ a _ _ _ _ _ source clock fee(Lookup.older _ _ _ _ _ a i X Y g source raw dim prev look)). Qed.
Theorem typed G q a Y g parent out (full:derives G(result q a Y g parent out)):
 derives G(Publish.result out a Y parent).
Proof. exact(Extension.forget G (receiver q a)(height_width q a)(a 3)(ext(a 1)(a 4))Y g parent out
 (ArithmeticTermTowerBounds.increasing 256 _ _)(and_left _ _ _ full)(and_right _ _ _ full)). Qed.
Print Assumptions newest.
Print Assumptions older.
Print Assumptions typed.
