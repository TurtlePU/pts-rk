(** Install the unchanged universe, including the code guard for the current lifted operand. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticAdditionCancellation
 ArithmeticArgumentPruning ArithmeticOffsetShiftProgram ArithmeticCallSyntax.
From ManuscriptFundedImages Require Image Donor.
From ManuscriptFundedBeta Require Cut.
From ManuscriptFundedSource Require Fees Bill.
From ManuscriptCutOffset Require Sorts Actions Bank Allocate Hidden.
From ManuscriptCutScope Require Board Reserve.
From ManuscriptFundedDepth Require Depth.
From ManuscriptFundedEntrance Require Original.
From ManuscriptFormationGraph Require CutFrames CutSpine CutBranches.
From ManuscriptFundedApplication Require Images.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation U:= (unary TSort).
Local Abbreviation row e op xs:=(fact(e 2)(Succ(e 1))op xs).
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Theorem action G mode e w tape seed base g n c i
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))(fees:derives G(Fees.conditions e))
 (root:derives G(Original.data e base g))(trace:derives G(CutFrames.traces mode e w tape seed))
 (depth:derives G(row e Natural[w 0;n]))(grade:derives G(row e Natural[c;i])):
 derives G(CutSpine.act_term mode e(w 5)(w 4)(U c)(U c)).
Proof.
 pose(d:=Image.depths _ mode e w tape seed base g n setup geo root trace depth).
 pose(bill:=Bill.paid G e geo fees).
 pose(raw:=and_left _ _ _(and_right _ _ _ setup));pose(dst:=and_left _ _ _(and_left _ _ _ setup)).
 destruct mode.
 - eapply(Donor.open_at G e w tape seed base g (Depth.target true w base n) _ setup geo fees root trace (Depth.crossings d)(Depth.current d)).
   intros J f mv0 R S T;cbv zeta;intros small cs pt sc.
   pose proof(mv0 _ setup)as st;rewrite CutBranches.setup_ren in st.
   pose proof(mv0 _ grade)as num;rewrite fact_rename in num;cbn [map]in num.
   pose proof(mv0 _ fees)as floor;rewrite Fees.moved in floor.
   pose(available:=Reserve.at_schedule J _ _ (and_left _ _ _ floor)).
   pose(cost:=transitive _ _ _ _ (fst(Board.prices J(rn f(e 1))))available).
   pose(wb:=transitive _ _ _ _ (ManuscriptCutScope.Rows.included J(Board.width(rn f(e 1))))cost).
   rewrite (Images.moved true e w),ArithmeticArgumentPruning.unary_rename.
   eapply(Cut.rank_image J (Board.width(rn f(e 1)))S (rn f(e 5))(rn f(e 6)) _ _ _ _ _ cs).
   + part (and_left _ _ _ st).
   + eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact wb|];part(and_left _ _ _ st).
   + exact(transitive _ _ _ _ (mv0 _ (Depth.crossings d))(Board.old_room _ _)).
   + exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ _ _)small cs sc).
   + exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (Board.old_room _ _)(and_left _ _ _(and_right _ _ _ st))cs num).
 - assert(room:derives G(Le(Bank.receiver(e 1))(e 5)))by part bill.
   eapply(Allocate.with_bank G (e 1)(e 5)(e 6)_ dst room);intros J f mv0 v bank.
   pose proof(mv0 _ setup)as st;rewrite CutBranches.setup_ren in st.
   pose proof(mv0 _ geo)as gm;rewrite ManuscriptCutScope.Tip.geometry_ren in gm.
   pose proof(mv0 _ fees)as floor;rewrite Fees.moved in floor.
   pose(paid:=Bill.paid J(act f e)gm floor).
   pose proof(mv0 _ grade)as num;rewrite fact_rename in num;cbn [map]in num.
   rewrite (Images.moved false e w),ArithmeticArgumentPruning.unary_rename.
   eapply(Sorts.action J(act f e)v _ _ _ _ (and_left _ _ _(and_right _ _ _ st))bank).
   + part gm.
   + part paid.
   + apply successor_right;exact(mv0 _ (Depth.crossings d)).
   + exact(mv0 _ (and_right _ _ _(Depth.amount d))).
   + exact num.
Qed.
Print Assumptions action.
