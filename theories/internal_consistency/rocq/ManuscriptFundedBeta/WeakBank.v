(** Rule 11 on a physical weakening tape.  Open the compact offset bank
    once and identify all supplied observations before entering the children. *)
From Stdlib Require Import Lists.List Lia.
From ManuscriptCutOffset Require Bank Price Allocate Actions Hidden.
From ManuscriptCutScope Require Tip.
From ManuscriptFormationGraph Require CutFrames CutSpine CutCollect CutBranches RuleGraph.
From ManuscriptFundedBeta Require Sources Site Redex Use Weak.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticTermTowerBounds ArithmeticOrderDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row e op xs:=(fact(e 6)(Succ(e 5))op xs).
Local Abbreviation off:= (CutSpine.act_term false).
Theorem run G(e w a:env) dm Z (setup:derives G(CutBranches.setup e))(geom:derives G(CutFrames.geometry e))
 (floors:le G(it 1024(e 1))(e 7))(width:derives G(Eq(e 19)(Bank.images(e 1))))
 (gd:derives G(RuleGraph.guard(e 1)(e 2)RuleGraph.beta a))(k:le G(w 5)(a 2))(amt:le G(w 4)(e 1))
 (num:derives G(row e Natural[w 2;Add(a 2)(w 4)]))(ctx:derives G(row e Context[Add(a 2)(w 4);w 3]))
 (sn:derives G(row e Natural[dm;Succ(Add(a 2)(w 4))]))
 (redex:derives G(off e(w 5)(w 4)(Sources.redex a)(w 16)))
 (classifier:derives G(off e(w 5)(w 4)(a 12)(w 17)))
 (contractum:derives G(off e(w 5)(w 4)(a 13)(w 18)))
 (use:Site.use G false e w a(Add(a 2)(w 4))dm Z):derives G Z.
Proof.
 pose(fund:=and_left _ _ _ setup);pose(dst:=and_left _ _ _ fund).
 pose(raw:=and_left _ _ _(and_right _ _ _ setup)).
 pose(wide:=and_left _ _ _(and_right _ _ _(and_right _ _ _ fund))).
 pose(base:=transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 256 G(e 7))wide).
 pose(room:=transitive _ _ _ _(Price.scheduled G(e 1))(transitive _ _ _ _ floors base)).
 assert(table:derives G(Actions.physical e)).
 { exact(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ geom))))). }
 assert(img:le G(Bank.images(e 1))(e 19)).
 { eapply left_equality;[exact width|apply reflexive]. }
 assert(small:le G(e 19)(e 7)).
 { eapply left_equality;[apply ArithmeticEquality.symmetry;exact width|].
   eapply transitive;[apply Price.images|].
   eapply transitive;[|exact floors];apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. }
 eapply(Allocate.with_bank G (e 1)(e 5)(e 6)Z dst room);intros J f mv0 v bank.
 eapply(Weak.select J(act f e)(act f w)(act f a)v(rn f dm)).
 - pose proof(mv0 _ gd)as g;rewrite (Tip.guard_ren true) in g.
   pose proof(mv0 _ raw)as r;rewrite model_rename in r.
   pose proof(mv0 _ table)as o;rewrite Hidden.physical_ren in o.
   pose proof(mv0 _ img)as fee;cbn [rename_formula] in fee;rewrite Allocate.images_ren in fee.
   pose proof(mv0 _ num)as n;rewrite fact_rename in n.
   pose proof(mv0 _ ctx)as c;rewrite fact_rename in c.
   pose proof(mv0 _ sn)as next;rewrite fact_rename in next.
   pose proof(mv0 _ redex)as red;rewrite Redex.image_ren,Sources.redex_ren in red.
   pose proof(mv0 _ classifier)as ty;rewrite Redex.image_ren in ty.
   pose proof(mv0 _ contractum)as body;rewrite Redex.image_ren in body.
   exact (((((((((((((g,r),bank),o),fee),mv0 _ small),mv0 _ k),mv0 _ amt),n),c),next),red),ty),body).
 - exact(Use.compose _ _ _ _ _ _ _ _ _ _ mv0 use).
Qed.
Print Assumptions run.
