(** Install the three actual cuts and both old pairs in a standalone bank.
    The extra reserve is a scratch width chosen by the root. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptDeletionWalk Require Services.
From ManuscriptPassTelescope Require LookupBanks.
From ManuscriptCompactHit Require Prepared.
From ManuscriptReachSetup Require Models Endpoint Standalone.
From ManuscriptReachRoot Require Layout Entry Test.
From ManuscriptReachPrice Require Geometry.
From ManuscriptReachComputation Require Computation.
From ManuscriptPricedDeletion Require Inputs.
From ManuscriptDeletionAllocation Require Tables.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped(rn f)).
Local Abbreviation le G n m := (derives G(Le n m)).
Local Opaque ArithmeticTermTowerBounds.iterate.
Record site G (p a:env) F : Type := Site {
 bank : Prepared.bank G p(Tables.bill(p 30));
 layout : Standalone.destination p;
 geometry : derives G(Geometry.frame p);
 receiver : Models.receiver G p;
 body_at : derives G(Layout.body p a);
 arg_at : derives G(Layout.operand p a);
 raw_at : derives G(Computation.old_cuts(p 3)(p 2)a);
 old_operand : derives G(Entry.old_operand p a);
 family : derives G(Layout.cut p(a 11)(a 8)(a 15));
 reserve : le G F(p 0);
 depth : le G(Succ(a 0))(p 30);
 full : le G(a 13)(p 30)
}.
Theorem at_bank G p W R V H L K CW CR a F
 (old:Models.models G W R V H L K)(body:derives G(Computation.old_body V H L K a))
 (arg:derives G(Computation.old_operand V H L K a))(raw:derives G(model CW CR(Succ CW)))
 (cuts:derives G(Computation.old_cuts CW CR a))
 (built:Endpoint.prices G p(Inputs.seed W V L CW F))(dst:Standalone.destination p)
 (tables:Prepared.bank G p(Tables.bill(p 30)))(incoming:Models.source G p)(out:Models.receiver G p):site G p a F.
Proof.
 destruct(Inputs.fits G W V L CW F)as [[[[w v]ell]cw]fee].
 rewrite <-(Endpoint.six_width _ _ _ built)in w,v,ell,cw,fee.
 pose(mid:=Endpoint.six_fits _ _ _ built).
 pose(wide:=ArithmeticTermTowerBounds.increasing 112 G(p 0)).
 assert(wr:le G W(p 3))by(rewrite(Endpoint.raw_width _ _ _ built);exact(transitive _ _ _ _ w wide)).
 assert(cwr:le G CW(p 3))by(rewrite(Endpoint.raw_width _ _ _ built);exact(transitive _ _ _ _ cw wide)).
 assert(lab:le G L(p 18))by(rewrite(Endpoint.label_width _ _ _ built),<-(Endpoint.six_width _ _ _ built);exact ell).
 pose(b:=Models.copy _ _ _ _ _ _ _ _ _ _ _ _ _ (Computation.body_fields a)old incoming wr v lab body).
 pose(u:=Models.copy _ _ _ _ _ _ _ _ _ _ _ _ _ (Computation.operand_fields a)old incoming wr v lab arg).
 assert(lr:le G L(p 16))by(rewrite(Standalone.label_width _ dst);eapply transitive;
  [exact(transitive _ _ _ _ ell mid)|apply(ArithmeticTermTowerBounds.increasing 1792)]).
 pose(raws:=Services.raw_banks _ p(Prepared.fixed _ _ _ tables)).
 pose(step:=transitive _ _ _ _ (LookupBanks.sz _ _ raws)(LookupBanks.zw _ _ raws)).
 pose(u':=Models.copy _ _ _ _ _ _ _ _ _ _ _ _ _ (Computation.operand_fields a)old out
   (transitive _ _ _ _ wr step)(transitive _ _ _ _ v(Services.receiver _ p 10 _ eq_refl (Prepared.fixed _ _ _ tables)))lr arg).
 pose(copy:=fun xs=>ArithmeticModelCarrier.original_fact G CW(p 3)CR(p 2)Substitute xs cwr raw(Models.raw incoming)).
 pose(left:=and_left _ _ _ cuts);pose(rest:=and_right _ _ _ cuts);pose(right:=and_left _ _ _ rest);pose(typecut:=and_right _ _ _ rest).

 constructor;[exact tables|exact dst|exact(Endpoint.geometry _ _ _ built)|exact out|exact b|exact u'| |exact(and_left _ _ _ u)| |exact fee| |].
 - exact(and_intro _ _ _ (copy _ left)(and_intro _ _ _ (copy _ right)(copy _ typecut))).
 - exact(ArithmeticModelCarrier.original_fact G CW(p 12)CR(p 13)Substitute _ (transitive _ _ _ _ cwr step)raw(Models.raw out)typecut).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0(and_left _ _ _ body))(transitive _ _ _ _ v mid)).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 3 left)(transitive _ _ _ _ cw mid)).
Qed.

Theorem prepare G W R V H L K CW CR a F Z
 (old:Models.models G W R V H L K)(body:derives G(Computation.old_body V H L K a))
 (arg:derives G(Computation.old_operand V H L K a))(raw:derives G(model CW CR(Succ CW)))
 (cuts:derives G(Computation.old_cuts CW CR a))
 (use:forall J f,TypingViews.moves G J f->forall p,site J p(act f a)(rn f F)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Standalone.prepare G(Inputs.seed W V L CW F));intros J f m p mid paid dst banks inc out.
 pose proof(m _ body)as b;rewrite Computation.old_body_ren in b.
 pose proof(m _ arg)as u;rewrite Computation.old_operand_ren in u.
 pose proof(m _ raw)as rw;rewrite model_rename in rw.
 pose proof(m _ cuts)as rows;rewrite Computation.old_cuts_ren in rows.
 exact(use J f m p(at_bank J p _ _ _ _ _ _ _ _ (act f a)(rn f F)
  (Models.move _ _ _ _ _ _ _ _ _ m old)b u rw rows paid dst banks inc out)).
Qed.
Print Assumptions prepare.
