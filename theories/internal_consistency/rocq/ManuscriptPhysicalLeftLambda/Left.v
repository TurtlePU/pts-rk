(** The three children of the left abstraction come from slots 0, 2 and
    1 of the original equality. Slot 2 is reused at its original key. *)
From Stdlib Require Import List Lia.
From ManuscriptBinderSources Require Fields Intake.
From ManuscriptMeasuredBinder Require Graft Lambda Projection.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormationOperator Require Side.
From ManuscriptArithmeticDecoration Require RuleStorage.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation old:=RuleGraph.lambda_eq.
Theorem lambda G W R lo out a g k p q b
 (v:=Fields.regs false a g k)(c:=RuleGraph.digit old a[p;q;b])
 (raw:derives G(model W R(Succ W)))(guard:derives G(RuleGraph.guard W R old a))
 (grow:le G W lo)(key:le G c W)(paid:le G(it 8140 lo)out)
 (source:Intake.physical G W R lo false v p q b):
 derives G(Side.saved out(tj(v 0)(v 1)(binary TLam(v 4)(v 8))(binary TPi(v 4)(v 6)))c).
Proof.
 destruct source as [dom ds ts fam].
 pose(ps:=[p;q;b]).
 pose(lift:=fun j h (s:derives G(Side.saved lo j h))(bound:le G h(codes ps))=>
  Side.grow G lo lo j h(codes ps)(reflexive _ _)bound s).
 apply(Graft.save G W R lo out RuleGraph.abstraction(Lambda.regs false a)(codes ps)c raw grow
  (transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 2442 8140 ltac:(apply PeanoNat.Nat.leb_le;reflexivity) G lo)paid)
  (fun i=>transitive _ _ _ _ (Lambda.fit _ _ _ false _ guard i)grow)
  (Lambda.guards _ _ _ false _ guard)(eq_reflexivity _ _)).
 - split;[left;exact(lift _ p(and_left _ _ _ ds)(RuleStorage.component ps 0 G))|].
   split;[right;exists b;exact(fam,RuleStorage.component ps 2 G)|].
   split;[left;exact(lift _ q(and_left _ _ _ ts)(RuleStorage.component ps 1 G))|exact tt].
 - apply Projection.last.
 - exact(transitive _ _ _ _ key grow).
Qed.
Print Assumptions lambda.
