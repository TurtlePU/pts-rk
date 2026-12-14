(** On the physical beta branch the classifying term is substituted along
    with the subject. The resulting tagged subject comes from the same
    measured derivation that the observer replay selected. *)
From Stdlib Require Import List.
From ManuscriptFinalBeta Require Observed Contractum.
From ManuscriptMeasuredBetaCut Require Physical Live.
From ManuscriptFullCutFunding Require Hardware Stage.
From ManuscriptFullCutObserver Require Tables Schema.
From ManuscriptFullCutRoot Require Entrance Answer.
From ManuscriptFundedBoard Require Board.
From ManuscriptFundedReplay Require Inputs.
From ManuscriptFundedEntrance Require Root Original.
From ManuscriptFundedSource Require Fees.
From ManuscriptFormationGraph Require RuleGraph CutBranches CutCodomain.
From ManuscriptFormationHeight Require Original.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R := (fact R(Succ W)).
Local Abbreviation le G n m := (derives G(Le n m)).
Local Ltac part h := first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Definition window W R (a:env) c q S H O K L P F :=
 Entrance.window W R(Board.V W c)H(Board.Q W c)S(Board.b W)c q
 (a 0)(a 1)(a 4)(a 3)(a 7)(a 5)(a 9)(Board.U W)O
 (Stage.extras K L(Hardware.width W c)F P).

Theorem at_bank G W R c a p0 p1 p2 q S H O K L P F u lu b lb
 (e:=window W R a c q S H O K L P F)
 (raw:derives G(model W R(Succ W)))(bank:Hardware.bank G W c S H O K L P F)
 (key:derives G(Eq(RuleGraph.digit RuleGraph.beta a[p0;p1;p2;q])c))
 (guard:derives G(RuleGraph.guard W R RuleGraph.beta a))
 (family:derives G(row W R Tree[p1;Physical.family a]))
 (body:derives G(row W R Tree[p2;Physical.body a]))
 (operand:derives G(row W R Tree[q;Physical.operand a]))
 (body_tag:derives G(ManuscriptFullCutObserver.Schema.tag e true p2 b lb))
 (arg_tag:derives G(ManuscriptFullCutObserver.Schema.tag e true q u lu)):
 derives G(ManuscriptFullCutRoot.Answer.result e(Physical.result a)(CutCodomain.root_cost q p2)u b).
Proof.
 destruct bank as [three oldtag newtag full offsets raw_paid depth_paid offset_paid old_paid new_paid full_paid offsets_paid].
 pose(board:=Board.from_tables G W R c q(a 0)(a 1)(a 4)(a 3)(a 7)(a 5)(a 9)p1 S H O raw operand family three).
 destruct board as [setup geo syntax_floor raw_floor images key_depth].
 pose(I:=Physical.entry G W R c q a S H O guard).
 pose(nums:=and_left _ _ _ I). pose(cuts:=and_right _ _ _ I).
 assert(fees:derives G(Fees.conditions e))by exact(and_intro _ _ _ syntax_floor(and_intro _ _ _ raw_floor images)).
 assert(ambient:derives G(Inputs.ambient e))by exact(and_intro _ _ _ geo(and_intro _ _ _ fees(Inputs.put G e(a 2)(a 11)nums))).
 assert(obs:derives G(subst_formula e ManuscriptFullCutObserver.Tables.X)).
 { rewrite ManuscriptFullCutObserver.Tables.applied. unfold ManuscriptFullCutObserver.Tables.bank.
   repeat first[exact oldtag|exact newtag|exact offsets|exact full|apply reflexive|apply and_intro]. }
 pose(live:=Live.from_cuts G e p2(a 6)(a 5)(a 13)(a 12)(a 2)(a 11)setup geo fees nums body
   (and_left _ _ _ cuts)(and_right _ _ _ cuts)).
 pose(paid:=Physical.height G a p0 p1 p2 q c key).
 pose(banks:=and_left _ _ _ setup). pose(dm:=and_left _ _ _(and_right _ _ _ banks)).
 assert(wq:le G W(e 5)).
 { eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 1024)|].
   eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 1024)|exact raw_floor]. }
 pose(ht:=ManuscriptFormationHeight.Original.from_tree G W R(e 3)(e 4)p2(Physical.body a)raw dm
   (ArithmeticTermTowerBounds.monotone 256 _ _ _ wq)body).
 pose(out:=Observed.at_frame G e p2 p2 (Physical.body a)(Physical.result a)(Root.tape e)
   obs setup ambient body ht paid(transitive _ _ _ _ (CutCodomain.below_charge G q p2)paid)
   (fst(fst live))(snd live)(snd(fst live))).
 eapply(Contractum.from_answer G e p2(a 13)(a 12)(a 6)(a 5)(a 2)u lu b lb _ wq
   (transitive _ _ _ _ paid _) (and_left _ _ _ banks)newtag body body_tag arg_tag _ _ out).
 Unshelve. all:first[part banks|part nums].
Qed.
Print Assumptions at_bank.
