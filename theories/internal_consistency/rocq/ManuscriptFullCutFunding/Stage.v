(** Prepare the actual codomain entry on the seven selected certificates.
    The original family may be measured in an earlier depth table. *)
From Stdlib Require Import List.
From ManuscriptFullCutFunding Require Hardware Price Tables.
From ManuscriptFormationGraph Require Application ProductRows RuleGraph CutBranches CutCodomain.
From ManuscriptFormationOperator Require Carriers.
From ManuscriptFundedBoard Require Board.
From ManuscriptFundedReplay Require Inputs Slot.
From ManuscriptFundedEntrance Require Original.
From ManuscriptFullCutRoot Require Entrance.
From ManuscriptFullCutObserver Require Tables.
From ManuscriptArithmeticDecoration Require TagInductionRules Storage TagPackets.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptLookupFull Require Rows.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticClauseInvariant ArithmeticAdditionCancellation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation key:=ManuscriptFullCutFunding.Price.key.
Definition extras K L X F P (i:nat):=match i with 21=>K|22=>L|23=>X|24=>F|25=>X|26=>P|_=>Zero end.
Definition window W R (a w:env)p q S H O K L P F:=
 let c:=key a p q in Entrance.window W R(Board.V W c)H(Board.Q W c)S(Board.b W)c q
 (a 0)(a 1)(a 4)(w 0)(a 7)(a 5)(w 3)(Board.U W)O(extras K L(Hardware.width W c)F P).
Definition arg (e:env):=tj(e 12)(e 13)(e 16)(e 14).
Record site G (e:env) c h y n g:Type:=Site {
 setup:derives G(CutBranches.setup e);
 ambient:derives G(Inputs.ambient e);
 tables:derives G(subst_formula e ManuscriptFullCutObserver.Tables.X);
 donor:derives G(row(e 1)(e 2)Tree[e 9;arg e]);
 donor_height:derives G(Depth.tree(e 3)(e 4)(e 9)(e 9));
 family:derives G(row(e 1)(e 2)Tree[c;CutCodomain.old e]);
 measured:derives G(Depth.tree(e 3)(e 4)c h);
 actual_cut:derives G(row(e 1)(e 2)Substitute[Zero;e 16;e 17;y]);
 paid:le G(CutCodomain.root_cost(e 9)h)(e 8);
 numbers:derives G(Original.data e n g)
}.
Theorem at_family G W R V0 H0 a w p q h S H O K L P F
 (c:=key a p q)(e:=window W R a w p q S H O K L P F)
 (raw:derives G(model W R(Succ W)))(earlier:derives G(Depth.model V0 H0))(grow:le G V0(Board.V W c))
 (bank:Hardware.bank G W c S H O K L P F)
 (guard:derives G(RuleGraph.guard W R RuleGraph.application a))
 (operand:derives G(row W R Tree[q;arg e]))
 (forms:derives G(ProductRows.data(Application.env_for W R V0 H0(a 0)(a 1)(a 4)(a 5)p)w))
 (height:derives G(Depth.tree V0 H0(w 7)h))(below:le G h p):
 site G e(w 7)h(a 8)(w 1)(w 5).
Proof.
 destruct bank as [three oldtag newtag full offsets raw_paid depth_paid offset_paid old_paid new_paid full_paid offsets_paid].
 pose(dim:=and_left _ _ _(and_right _ _ _ three)).
 pose(nums:=Slot.entry G W R V0 H0(Board.Q W c)S(Board.b W)c q a w(Board.U W)O p raw guard forms).
 unfold ProductRows.data in forms;cbn [ArithmeticClauseInvariant.formulas]in forms.
 pose(body:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ forms)))))).
 pose(board:=Board.from_tables G W R c q(a 0)(a 1)(a 4)(w 0)(a 7)(a 5)(w 3)(w 7)S H O raw operand body three).
 destruct board as [base geom syntax_floor raw_floor images key_depth].
 constructor.
 - exact base.
 - apply and_intro;[exact geom|apply and_intro;[|exact(Inputs.put G e(w 1)(w 5)nums)]].
   exact(and_intro _ _ _ syntax_floor(and_intro _ _ _ raw_floor images)).
 - rewrite ManuscriptFullCutObserver.Tables.applied. unfold ManuscriptFullCutObserver.Tables.bank.
   repeat first[exact oldtag|exact newtag|exact offsets|exact full|apply reflexive|apply and_intro].
 - exact operand.
 - exact(and_right _ _ _(and_right _ _ _(and_right _ _ _ base))).
 - exact body.
 - exact(Carriers.height _ _ _ _ _ _ _ earlier dim grow height).
 - exact(and_right _ _ _(and_right _ _ _(and_right _ _ _(Slot.old _ _ _ _ guard)))).
 - exact(ManuscriptFullCutFunding.Price.at_application _ _ _ _ _ below).
 - exact nums.
Qed.
Print Assumptions at_family.
