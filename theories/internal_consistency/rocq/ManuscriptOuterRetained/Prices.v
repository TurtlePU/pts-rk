(** Price the two processed subjects from their physical pass and their old
    and new typings. The visible output is paid by the entire application. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram GradeInduction.
From ManuscriptPositiveRouting Require HitTyping RoundBudget Settings.
From ManuscriptHitPricedStart Require Endpoint.
From ManuscriptCompactPassInput Require TypedWire.
From ManuscriptPassCertificateCost Require Double Composition.
From ManuscriptPricedReturn Require AtApplication Heights Payment.
From ManuscriptReachSetup Require Models.
From ManuscriptOperandWeakening Require Install Conversion.
From ManuscriptApplicationJoin Require Shell.
From ManuscriptOuterRetained Require Site Application.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation pool:=AtApplication.pool.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Local Lemma wire G e W R V H n D E c s T g h x y count q U
 (M:derives G(HitTyping.models e))(raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (old:derives G(GradeInduction.typed(e 12)(e 13)n D E c s T g))
 (new:derives G(GradeInduction.typed V H n D E q x U g))
 (run:derives G(HitTyping.pass e s h x y count)):le G x(Q(e 12)).
Proof.
 pose(p:=fun j=>nth j[e 12;e 13;e 10;e 11;V;H;W;R;e 16;e 17;e 18;e 19;Succ(e 4);
  s;h;Zero;x;y;count;n;D;E;c;T;g;D;E;q;U;g]Zero).
 apply(TypedWire.priced G p).
 exact(and_intro _ _ _ (and_intro _ _ _(Settings.old_raw _ _ M)(Settings.old_typing _ _ M))
  (and_intro _ _ _ (and_intro _ _ _ raw six)(and_intro _ _ _(Settings.phy_raw _ _ M)
  (and_intro _ _ _(Settings.phy_pass _ _ M)(and_intro _ _ _ run(and_intro _ _ _ old new)))))).
Qed.
Section Estimates.
Context G e a t (s:Site.input G e a t).
Let M:=Site.models s. Let fund:=Site.funding s. Let site:=Site.physical_rows s.
Let head:=and_left _ _ _(Site.whole site).
Lemma old_fit:le G(HitTyping.app_cert a)(e 20).
Proof. exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 3 head)ltac:(part fund)). Qed.
Lemma fields:Install.fit G(Q(pool e a))[a 3;a 4;a 5;a 6;t 2;t 4;a 8].
Proof.
 pose(op:=and_left _ _ _(Site.old_operator site));pose(arg:=and_left _ _ _(Site.old_operand site)).
 pose(fit:=Endpoint.entering G e a).
 assert(v:le G(e 12)(pool e a))by(eapply transitive;[|exact fit];part fund).
 assert(w:le G(e 10)(pool e a))by(eapply transitive;[|exact fit];part fund).
 pose(six:=transitive _ _ _ _ v(ArithmeticTermTowerBounds.increasing 2 G(pool e a))).
 pose(raw:=transitive _ _ _ _ w(ArithmeticTermTowerBounds.increasing 2 G(pool e a))).
 pose(new:=fun c s0 T g h x y count q(old:derives G(GradeInduction.typed(e 12)(e 13)(a 0)(a 1)(a 2)c s0 T g))
   (typed:derives G(GradeInduction.typed(e 6)(e 7)(a 0)(a 1)(a 2)q x T g))
   (run:derives G(HitTyping.pass e s0 h x y count))=>transitive _ _ _ _
   (wire _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M(Settings.raw _ _ M)(Settings.dest_typing _ _ M)old typed run)
   (Double.mono G _ _ v)).
 pose(fn:=new _ _ _ _ _ _ _ _ _ op(and_left _ _ _(Site.operator s))(Site.operator_pass site)).
 pose(val:=new _ _ _ _ _ _ _ _ _ arg(and_left _ _ _(Site.operand s))(Site.operand_pass site)).
 pose(orig:=Site.original site).
 repeat apply Conversion.cons_fit;first[exact fn|exact val|
 exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0(orig 0 _ _ eq_refl))raw)|
 exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0(orig 1 _ _ eq_refl))raw)|
 exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 5 arg)six)|
 exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 2(orig 3 _ _ eq_refl))raw)|
 exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 4 arg)six)|apply Conversion.nil_fit].
Qed.

Lemma operand_edge:le G(t 15)(Q(pool e a)).
Proof. exact(transitive _ _ _ _ (Site.edge_price s)(Double.mono _ _ _(Heights.operand G(e 20)(a 9)(a 10)))). Qed.
Lemma cut_fields:Install.fit G(Q(Payment.inputs(pool e a)))[t 4;a 6;a 8].
Proof.
 pose(widen:=transitive _ _ _ _ (Heights.start G(pool e a))(Heights.grow G 0 64 _ ltac:(lia))).
 intros x h;eapply transitive;[apply fields|apply Double.mono,widen].
 cbn [In] in *;tauto.
Qed.
Theorem written:le G(Application.key a t)(Q(Payment.written(pool e a))).
Proof.
 pose(v:=fun i=>nth i[t 2;t 4;Zero;Zero;Zero;Zero;a 5;a 6]Zero).
 pose(p:=pool e a).
 assert(fs:Install.fit G(Q p)(Shell.fields a v)).
 { intros x h;apply fields;cbn [Shell.fields v nth In]in *;tauto. }
 pose(l:=transitive _ _ _ _(Site.operator_price s)(Double.mono _ _ _(Heights.operator G(e 20)(a 9)(a 10)))).
 pose(r:=transitive _ _ _ _(Site.operand_price s)(Double.mono _ _ _(Heights.operand G(e 20)(a 9)(a 10)))).
 pose(bound:=Shell.charge G a v(t 11)(t 12)p fs l r).
 eapply transitive;[exact bound|apply Double.mono].
 assert(start:le G p(Heights.scale 6 p)).
 { eapply transitive;[apply Heights.start|apply Heights.grow;lia]. }
 eapply transitive;[apply(Payment.steps G 21 6 p p ltac:(lia) ltac:(lia) (Heights.unit _ _ _ _)start)|apply Heights.grow;lia].
Qed.
Lemma visible W R V H c T (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (out:derives G(GradeInduction.typed V H(a 0)(a 1)(a 2)c(t 6)T(a 12))):
 Install.fit G(it 768(e 20))[a 0;a 1;a 2;t 6;a 14;a 12].
Proof.
 assert(v:le G(e 12)(e 20))by(part fund).
 pose(bound:=transitive _ _ _ _ v(ArithmeticTermTowerBounds.increasing 768 G(e 20))).
 pose(old:=fun i=>transitive _ _ _ _ (Workspace.field _ _ _ _ _ i head)bound).
 pose(x:=wire _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M raw six head out(Site.entire_pass site)).
 assert(cap:le G(t 6)(it 768(e 20))).
 { eapply transitive;[exact x|]. eapply transitive;[exact(Double.mono _ _ _ v)|exact(ArithmeticTermTowerBounds.height_monotone 2 768 ltac:(lia) G(e 20))]. }
 repeat apply Conversion.cons_fit;first[exact(old 0)|exact(old 1)|exact(old 2)|exact cap|
   exact(old 5)|exact(old 6)|apply Conversion.nil_fit].
Qed.
End Estimates.
Print Assumptions written.
Print Assumptions visible.
