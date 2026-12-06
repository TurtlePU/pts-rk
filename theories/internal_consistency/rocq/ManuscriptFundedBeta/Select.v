(** Select every changed cut-mode beta field from the trace, the original
    guard and its three literal visible images. The compact table is local. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From ManuscriptCutScope Require Board Tip Hidden Reserve.
From ManuscriptCutTip Require Scoped.
From ManuscriptFundedBeta Require Sources Site Visible Chosen Use.
From ManuscriptFormationGraph Require CutFrames CutSpine RuleGraph CutBranches CutAppView CutAppGuards.
From ManuscriptArithmeticPass Require Workspace PassFunding.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticRawSubstitutionModelSyntax ArithmeticShiftEnvelopes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation oldrow e op xs:=(fact(e 2)(Succ(e 1))op xs).
Local Abbreviation row e op xs:=(fact(e 6)(Succ(e 5))op xs).
Local Abbreviation rn:=rename_term.
Record available G(e w a:env)tape seed base m dm:Type:=Available {
 setup:derives G(CutBranches.setup e);
 geom:derives G(CutFrames.geometry e);
 trace:derives G(CutFrames.traces true e w tape seed);
 root:derives G(oldrow e Natural[e 12;base]);
 donor:derives G(oldrow e Scope[base;e 16]);
 guard:derives G(RuleGraph.guard(e 1)(e 2)(CutAppGuards.tag true)a);
 depth:derives G(Eq(a 2)(Succ m));cutoff:le G(w 5)m;
 number:derives G(row e Natural[w 2;m]);context_row:derives G(row e Context[m;w 3]);
 successor:derives G(row e Natural[dm;Succ m]);
 source_fee:le G(it 409(e 1))(e 7);dest_fee:le G(it 256(e 7))(e 5);
 images:derives G(Visible.cuts(e 5)(e 6)(w 5)(w 4)a(w 16)(w 17)(w 18))
}.
Lemma move G J f e w a t z n m dm (mv0:mv G J f)(ambient:available G e w a t z n m dm):
 available J(act f e)(act f w)(act f a)(rn f t)(rn f z)(rn f n)(rn f m)(rn f dm).
Proof.
 destruct ambient as [st ge tr ro op gd eq k nr cx sc sf df im].
 constructor;try exact(mv0 _ eq);try exact(mv0 _ k).
 all:let get h lem:=let x:=fresh in pose proof(mv0 _ h)as x;rewrite lem in x;exact x in
  try first[get st CutBranches.setup_ren|get ge Tip.geometry_ren|get tr Tip.trace_ren|get ro fact_rename|get op fact_rename|
   get gd (Tip.guard_ren true)|get nr fact_rename|get cx fact_rename|get sc fact_rename|get im Visible.cuts_ren].
 all:let get h:=let x:=fresh in pose proof(mv0 _ h)as x;cbn [rename_formula]in x;rewrite ArithmeticTermTowerBounds.iterate_rename in x;exact x in
 first[get sf|get df].
Qed.
Local Lemma board_height:Board.stages<=409.
Proof.
 pose proof (Reserve.compose_height ArithmeticRawSubstitutionModelSyntax.target
   ArithmeticRawSubstitutionModelSyntax.target_subst (Board.width(Var 0)) 128 256
   ltac:(vm_compute;lia) ltac:(vm_compute;lia)) as product.
 pose proof (Reserve.compose_height ArithmeticShiftEnvelopes.limit
   ArithmeticShiftEnvelopes.limit_subst (Scoped.width(Var 0)) 128 128
   ltac:(vm_compute;lia) ltac:(vm_compute;lia)) as shift.
 apply Nat.max_lub.
 - exact(Nat.le_trans _ (128+256) 409 product ltac:(lia)).
 - exact(Nat.le_trans _ (128+128) 409 shift ltac:(lia)).
Qed.
Local Lemma inside G e w a tape seed base m dm H Z (site:available G e w a tape seed base m dm)
 (compact:derives G(model(e 7)H(Succ(e 7))))(use:Site.use G true e w a m dm Z):derives G Z.
Proof.
 pose(orig:=site);destruct site as [st ge tr root op gd eq k num ctx sn narrow wide im].
 pose(src:=and_left _ _ _(and_right _ _ _ st));pose(fee:=and_left _ _ _ st);pose(dst:=and_left _ _ _ fee).
 assert(board:le G(Board.price(e 1))(e 7)).
 { exact(transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone Board.stages 409 board_height G(e 1)) narrow). }
 eapply(Hidden.from_numbers G true e w a tape seed base m Z ge src dst board
 (and_left _ _ _(and_right _ _ _(and_right _ _ _ fee)))root op tr gd eq k num).
 intros J f mv0 S T A B l got;destruct(move _ _ _ _ _ _ _ _ _ _ _ mv0 orig)as [st' _ _ _ _ gd' _ _ n' c' s' paid room acts].
 pose proof(mv0 _ compact)as cm;rewrite model_rename in cm.
 exact(Chosen.from_board J(act f e)(act f w)(act f a)(rn f m)(rn f dm)S T A B l(rn f H) _ got gd'
  (and_left _ _ _(and_right _ _ _ st'))cm(and_left _ _ _(and_left _ _ _ st'))paid room n' c' s' acts(Use.compose _ _ _ _ _ _ _ _ _ _ mv0 use)).
Qed.
Theorem cut G(e w a:env)tape seed base m dm Y Z
 (st:derives G(CutBranches.setup e))(ge:derives G(CutFrames.geometry e))(tr:derives G(CutFrames.traces true e w tape seed))
 (root:derives G(oldrow e Natural[e 12;base]))(op:derives G(oldrow e Scope[base;e 16]))
 (gd:derives G(RuleGraph.guard(e 1)(e 2)RuleGraph.beta a))(eq:derives G(Eq(a 2)(Succ m)))(k:le G(w 5)m)
 (num:derives G(row e Natural[w 2;m]))(ctx:derives G(row e Context[m;w 3]))(sn:derives G(row e Natural[dm;Succ m]))
 (small:le G(it 409(e 1))(e 7))(big:le G(it 256(e 7))(e 5))
 (syntax:derives G(CutFrames.syntax true e w(RuleGraph.label RuleGraph.beta a)Y))(use:Site.use G true e w a m dm Z):
 derives G Z.
Proof.
 pose(view:=CutAppView.read _ true true e w a Y syntax).
 pose(actions:=and_right _ _ _(and_right _ _ _(and_right _ _ _ view))).
 pose(im:=and_intro _ _ _ (and_left _ _ _ actions)(and_intro _ _ _(and_right _ _ _(and_right _ _ _ actions))(and_left _ _ _(and_right _ _ _ actions)))).
 pose(site:=Available _ _ _ _ _ _ _ _ _ st ge tr root op gd eq k num ctx sn small big im).
 eapply(PassFunding.open_original G(e 7));intros J f mv0 H model_b _.
 exact(inside _ _ _ _ _ _ _ _ _ H _ (move _ _ _ _ _ _ _ _ _ _ _ mv0 site)model_b(Use.compose _ _ _ _ _ _ _ _ _ _ mv0 use)).
Qed.
Print Assumptions cut.
