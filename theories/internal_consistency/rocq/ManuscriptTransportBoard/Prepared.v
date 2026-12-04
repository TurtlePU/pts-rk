(** Physical source rows and the stored context seed for the second replay.
    Both observers refer to the same intermediate tagger. *)
From Stdlib Require Import List Lia PeanoNat.
From ManuscriptTransportBoard Require Boards.
From ManuscriptStandaloneWeak Require Site Operations Prefix.
From ManuscriptFormationGraph Require CutFrames CutBranches.
From ManuscriptCutOffset Require Price.
From PTSrk.SelfConsistency Require Import ArithmeticRawSubstitutionModelSyntax ArithmeticContextConstructors ArithmeticBinaryConstructors ArithmeticSuccessorDeductions ArithmeticModelCarrier.
From ManuscriptAnnotatedRetag Require Lift Cut.
From ManuscriptMeasuredRebase Require Public Insertion Converted Endpoint.
From ManuscriptMeasuredRoot Require Start.
From ManuscriptMeasuredCut Require Planning.
From ManuscriptFormationGraph Require MeasuredRow CutState.
From ManuscriptFundedBoard Require Board Three.
From ManuscriptShiftSchema Require Schema.
From ManuscriptShiftReadback Require Readback.
From ManuscriptShiftAllocator Require Receiver.
From ManuscriptCutOffset Require Bank Actions.
From ManuscriptFullCutObserver Require Tables.
From ManuscriptArithmeticDecoration Require TagInduction TagPackets.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetSubstitutionSetup ArithmeticTermTowerBounds ArithmeticAdditionCancellation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation slots:=ManuscriptMeasuredRebase.Endpoint.slots.
Local Abbreviation fee:=ManuscriptMeasuredRebase.Endpoint.fee.
Definition lift B R a cap (s:env):=Lift.board(Workspace.price B)R a cap(s 0)(s 1)(s 2)(s 3)(s 4)(s 5).
Definition cut (e:env) a x t y u cu hu cap (r:env):=
 Cut.board(e 5)(e 6)cap cu hu(slots a x t y u)(r 0)(r 1)(r 2)(e 22)(r 4)(r 5)(r 6).
Section Installed.
Context {G B R V H a d c h x t y u}{cap1 cap2:term}{s r v:env}
 (D:Public.inputs G B R V H a d c h x t y u).
Let W:=Workspace.price B.
Let e:=lift B R a cap1 s.
Let r':=Boards.share s r.
Context (one:derives G(Boards.first W cap1 s))(two:derives G(Boards.second W cap1 cap2 r'))
 (bank:derives G(ArithmeticOffsetSubstitutionSetup.conditions(Bank.instance W(e 5)(s 0)v)))
 (left:le G(Insertion.ceiling a h)cap1)(right:le G(Converted.height a d)cap1)
 (total:le G(fee a d h)cap2).
Lemma stage :Insertion.prepared G e a.
Proof.
 pose(ph:=Insertion.prepare G B R V H a cap1(s 0)(s 1)(s 2)v(Public.site _ _ _ _ _ _ _ _ _ _ _ _ _ D)
  (Public.raw _ _ _ _ _ _ _ _ _ _ _ _ _ D)(Public.dim _ _ _ _ _ _ _ _ _ _ _ _ _ D)
  (Public.depth_room _ _ _ _ _ _ _ _ _ _ _ _ _ D)(Public.fields _ _ _ _ _ _ _ _ _ _ _ _ _ D)
  (and_left _ _ _ one)bank).
 destruct ph as [geo setup funds roots layout ctx stored doff]. constructor.
 - exact geo.
 - exact setup.
 - exact funds.
 - exact roots.
 -   destruct D as [site src dim inc inputs signed body clock xs ts sx st].
   pose(dst:=and_left _ _ _(and_left _ _ _ one)).
   pose(wb:=ArithmeticTermTowerBounds.increasing 1024 G W).
   pose(rawfloor:=and_left _ _ _(and_right _ _ _ funds)).
   pose(bq:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 1024 G(e 7))rawfloor).
   pose(wq:=transitive _ _ _ _ wb bq).
   pose(BW:=ArithmeticTermTowerBounds.increasing 256 G B).
   pose(Bb:=transitive _ _ _ _ BW wb).
   pose(copy:=fun k a=>ArithmeticModelCarrier.original_fact G W(e 5)R(s 0) k a wq src dst).
 pose(syn:=fun i=>if Nat.ltb i 17 then a i else Zero).
 assert(small:Workspace.small G syn B).
 { intro i;unfold syn;destruct(Nat.ltb i 17)eqn:eq;[apply inputs,Nat.ltb_lt,eq|apply zero]. }
 pose(inner:=Workspace.pay G(ext(ext(Var 1)(Var 10))(Var 15))syn B ltac:(vm_compute;lia)small).
 pose(before:=Workspace.pay G(ext(Var 1)(Var 10))syn B ltac:(vm_compute;lia)small).
 pose(after:=Workspace.pay G(ext(Var 1)(Var 4))syn B ltac:(vm_compute;lia)small).
 assert(within:forall i,i<17->derives G(Le(a i)W))by(intros i hi;exact(transitive _ _ _ _ (inputs i hi)BW)).
 assert(within_b:forall i,i<17->derives G(Le(a i)(e 7)))by(intros i hi;exact(transitive _ _ _ _ (inputs i hi)Bb)).
 pose(cnum:=copy _ _ (ManuscriptStandaloneWeak.Site.dn site));pose(snum:=copy _ _ (ManuscriptStandaloneWeak.Site.ds site)).
 assert(subfee:derives G(Le(ArithmeticRawSubstitutionModelSyntax.target W)(e 5))).
 { eapply transitive;[apply Price.compacted|];eapply transitive;[|exact bq].
   apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. }
 pose(cancel:=Operations.cancel _ _ _ _ _ _ _ _ _ src dst subfee(ManuscriptStandaloneWeak.Site.subject site)(ManuscriptStandaloneWeak.Site.inner_scope site)(ManuscriptStandaloneWeak.Site.decl_shift site)).
 pose(ns:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1(ManuscriptStandaloneWeak.Site.ds site))wb).
 exact(Prefix.layout G e(a 2)(a 16)(a 13)(a 15)(a 4)geo setup(within 16 ltac:(lia))inner
   cnum snum(copy _ _ (ManuscriptStandaloneWeak.Site.dd site))cancel(copy _ _ (ManuscriptStandaloneWeak.Site.left_shift site))ctx ns(within_b 2 ltac:(lia))
   (transitive _ _ _ _ after wb)(within_b 13 ltac:(lia))).

 - exact ctx.
 - exact stored.
 - exact doff.

Qed.
Lemma operand:derives G(MeasuredRow.pack(e 5)(s 0)(e 3)(s 1)(Converted.operand a)(Converted.height a d)).
Proof.
 apply(ManuscriptMeasuredRebase.Endpoint.packed _ (Insertion.window W R a cap1(s 0)(s 1)(s 2))).
 apply(Converted.run G B R V H a cap1(s 0)(s 1)(s 2)v d (Public.site _ _ _ _ _ _ _ _ _ _ _ _ _ D)
   (Public.raw _ _ _ _ _ _ _ _ _ _ _ _ _ D)(Public.fields _ _ _ _ _ _ _ _ _ _ _ _ _ D)bank).
 - exact(Insertion.prepare _ _ _ _ _ _ _ _ _ _ _ (Public.site _ _ _ _ _ _ _ _ _ _ _ _ _ D)
    (Public.raw _ _ _ _ _ _ _ _ _ _ _ _ _ D)(Public.dim _ _ _ _ _ _ _ _ _ _ _ _ _ D)(Public.depth_room _ _ _ _ _ _ _ _ _ _ _ _ _ D)
    (Public.fields _ _ _ _ _ _ _ _ _ _ _ _ _ D)(and_left _ _ _ one)bank).
 - exact(Public.signed _ _ _ _ _ _ _ _ _ _ _ _ _ D).
 - exact right.
Qed.
Lemma original:derives G(TagPackets.packet W(s 3)c).
Proof.
 exact(TagInduction.typing G W R(s 3)c _ _ _ _ (Public.raw _ _ _ _ _ _ _ _ _ _ _ _ _ D)
  (and_left _ _ _(and_left _ _ _(and_right _ _ _ one)))(Public.typed _ _ _ _ _ _ _ _ _ _ _ _ _ D)).
Qed.
Lemma observers cu hu:derives G(Tables.bank(cut e a x t y u cu hu cap2 r')).
Proof.
 pose(bundle:=and_left _ _ _(and_right _ _ _ two)).
 exact(and_intro _ _ _ (and_intro _ _ _(and_left _ _ _ bundle)
   (and_intro _ _ _(and_left _ _ _(and_right _ _ _ bundle))
   (and_intro _ _ _(and_right _ _ _(and_right _ _ _ bundle))(reflexive _ _))))
   (and_intro _ _ _(and_right _ _ _(and_right _ _ _ two))(reflexive _ _))).
Qed.
Lemma room:le G(e 3)(Start.raw_width(e 5)cap2).
Proof. eapply transitive;[exact(ArithmeticTermTowerBounds.height_monotone 256 1024 ltac:(lia) G(e 5))|].
 eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 1024)|apply ArithmeticAdditionCancellation.extend_right]. Qed.
Lemma run_lift full labels Z (tag:derives G(Schema.tag e true c full labels))
 (go:Readback.use G e(Insertion.label a y u)(Insertion.ceiling a h)(Succ Zero)(Succ Zero)full Z):derives G Z.
Proof.
 pose(ph:=stage). destruct D as [site raw dim inc fits edge tree depth xs ts sx st].
 exact(Lift.at_board G B R V H a cap1(s 0)(s 1)(s 2)v c h x t y u(s 3)(s 4)(s 5)full labels Z
  site raw dim inc fits(and_left _ _ _ one)bank(and_left _ _ _(and_right _ _ _ one))
  ph left tree depth xs ts sx st tag go).
Qed.
End Installed.

Record supply G B R V H a d c h x t y u cap1 cap2 s r v:Type:=Supply {
 rows:Public.inputs G B R V H a d c h x t y u;
 first:derives G(Boards.first(Workspace.price B)cap1 s);
 second:derives G(Boards.second(Workspace.price B)cap1 cap2(Boards.share s r));
 offsets:derives G(ArithmeticOffsetSubstitutionSetup.conditions
    (Bank.instance(Workspace.price B)(Public.Q B cap1)(s 0)v));
 shift_height:le G(Insertion.ceiling a h)cap1;
 lookup_height:le G(Converted.height a d)cap1;
 cut_height:le G(fee a d h)cap2
}.
Arguments rows {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments first {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments second {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments offsets {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments shift_height {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments lookup_height {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments cut_height {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
Definition use G B R V H a d c h x t y u cap1 cap2 Z:=forall J f,mv G J f->forall s r v,
 supply J(rn f B)(rn f R)(rn f V)(rn f H)(act f a)(rn f d)(rn f c)(rn f h)
  (rn f x)(rn f t)(rn f y)(rn f u)(rn f cap1)(rn f cap2)s r v->derives J(rename_formula f Z).
Theorem from_inputs G B R V H a d c h x t y u cap1 cap2 Z
 (D:Public.inputs G B R V H a d c h x t y u)
 (left:le G(Insertion.ceiling a h)cap1)(right:le G(Converted.height a d)cap1)
 (total:le G(fee a d h)cap2)(go:use G B R V H a d c h x t y u cap1 cap2 Z):derives G Z.
Proof.
 eapply(Boards.open_two G(Workspace.price B)cap1 cap2);intros J f m s r v one two bank.
 unfold Workspace.price in one,two,bank;rewrite ArithmeticTermTowerBounds.iterate_rename in one,two,bank.
 apply(go J f m s r v);constructor;first[exact(Public.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m D)|
 exact one|exact two|exact bank|exact(m _ left)|exact(m _ right)|exact(m _ total)].
Qed.
Print Assumptions from_inputs.
