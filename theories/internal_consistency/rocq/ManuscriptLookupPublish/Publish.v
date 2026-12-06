From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticTermTowerBounds.
From ManuscriptStandaloneWeak Require Input Site Lookup.
From ManuscriptFormationOperator Require Reserve.
From ManuscriptFormationHeight Require Depth.
From ManuscriptFundedBoard Require Board.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptLookupPublish Require Cost Repack.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition result z a Y parent:=Reserve.typed z(a 3)(ext(a 1)(a 4))Y parent.
Lemma moved z a Y parent f:rename_formula f(result z a Y parent)=result(rename_term f z)(act f a)(rename_term f Y)(rename_term f parent).
Proof. unfold result;rewrite Reserve.moved;reflexivity. Qed.

Theorem from_lookup G W V a X g Y parent z (b:=Lookup.at_sort a X g)
 (height:le G(Site.height a)parent)(fee:le G(Cost.bill W V(Site.height a))z)
 (out:derives G(Lookup.result W V b Y)):derives G(result z a Y parent).
Proof.
 exact(Repack.publish G(Board.Q(Cost.donor W V)(Site.height a))(Board.V(Cost.donor W V)(Site.height a))
 (a 3)(ext(a 1)(a 4))Y g(Site.height a)parent z
 (ArithmeticTermTowerBounds.increasing 256 _ _)height fee out).
Qed.

Theorem newest G W R V H a g Y parent q z (b:=Lookup.at_sort a(a 4)g)
 (D:Input.source G W R V H b)(raw:derives G(model W R(Succ W)))(md:derives G(Depth.model V H))
 (look:derives G(row W R Lookup[ext(a 1)(a 4);Zero;Y]))(height:le G(Site.height a)parent)
 (w:le G W q)(v:le G V q)(scheduled:le G(it Cost.levels q)z):derives G(result z a Y parent).
Proof.
 exact(from_lookup _ _ _ a _ _ _ _ _ height(Cost.paid _ _ _ _ _ _ _ _ D w v scheduled)
  (Lookup.newest G W R V H a g Y D raw md look)).
Qed.
Theorem older G W R V H a i X Y g parent q z (b:=Lookup.at_sort a X g)
 (D:Input.source G W R V H b)(raw:derives G(model W R(Succ W)))(md:derives G(Depth.model V H))
 (old:derives G(row W R Lookup[a 1;i;X]))(look:derives G(row W R Lookup[ext(a 1)(a 4);Succ i;Y]))
 (height:le G(Site.height a)parent)(w:le G W q)(v:le G V q)(scheduled:le G(it Cost.levels q)z):derives G(result z a Y parent).
Proof.
 exact(from_lookup _ _ _ a _ _ _ _ _ height(Cost.paid _ _ _ _ _ _ _ _ D w v scheduled)
  (Lookup.older G W R V H a i X Y g D raw md old look)).
Qed.
Print Assumptions newest.
Print Assumptions older.
