(** Both local steps write the actual weakening result back at the parent digit. *)
From SourceInduction Require Import SourceLengths.
From ManuscriptLookupPublish Require Publish.
From ManuscriptStandaloneWeak Require Input Site Lookup.
From ManuscriptLookupPrice Require Schedule.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation row q R op xs:=(fact R(Succ q)op xs).
Section Receiver.
Context (G:list formula)(q R H:term)(a:env)(Y g parent out:term).
Context (raw:derives G(model q R(Succ q)))(dim:derives G(Depth.model(Schedule.depth q)H)).
Context (height:le G(Site.height a)parent)(scheduled:le G(it Schedule.levels q)out).
Theorem newest (b:=Lookup.at_sort a(a 4)g)(source:Input.source G q R(Schedule.depth q)H b)
 (look:derives G(row q R Lookup[ext(a 1)(a 4);Zero;Y])):derives G(Publish.result out a Y parent).
Proof. exact(Publish.from_lookup G q (Schedule.depth q) a (a 4) g Y parent out height
  (Schedule.paid _ _ _ _ _ _ source scheduled)(Lookup.newest G q R _ H a g Y source raw dim look)). Qed.
Theorem older i X (b:=Lookup.at_sort a X g)(source:Input.source G q R(Schedule.depth q)H b)
 (old:derives G(row q R Lookup[a 1;i;X]))(look:derives G(row q R Lookup[ext(a 1)(a 4);Succ i;Y])):
 derives G(Publish.result out a Y parent).
Proof. exact(Publish.from_lookup G q (Schedule.depth q) a X g Y parent out height
  (Schedule.paid _ _ _ _ _ _ source scheduled)(Lookup.older G q R _ H a i X Y g source raw dim old look)). Qed.
End Receiver.
Print Assumptions newest.
Print Assumptions older.
