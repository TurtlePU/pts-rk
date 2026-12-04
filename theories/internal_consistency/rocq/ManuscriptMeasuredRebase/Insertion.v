(** Install the declaration and execute the weak visit on a fresh replay board. *)
From Stdlib Require Import List Lia PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticRawSubstitutionModelSyntax ArithmeticContextConstructors ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors ArithmeticTermTowerBounds
 ArithmeticOffsetSubstitutionSetup ArithmeticSuccessorDeductions ArithmeticCallSyntax ArithmeticModelCarrier.
From ManuscriptStandaloneWeak Require Site Operations Prefix.
From ManuscriptMeasuredRebase Require Action Below.
From ManuscriptFundedApplication Require Payment.
From ManuscriptFundedEntrance Require Original.
From ManuscriptFundedSource Require Fees.
From ManuscriptFundedFrame Require Frame.
From PTSrk.SelfConsistency Require Import ArithmeticShiftOutputScope ArithmeticShiftEnvelopes.
From ManuscriptFormationDepth Require SymbolicRules Symbolic.
From ManuscriptFormationOperator Require Tiles Carriers.
From ManuscriptFormationGraph Require CutCodomain CutFrames CutSpine CutAppBase CutCollect MeasuredRow.
From ManuscriptFormationHeight Require Original Depth.
From ManuscriptFundedBoard Require Board Three.
From ManuscriptCutOffset Require Actions Bank Price.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation price:=Workspace.price.
Definition ceiling (a:env) h:=Add(Succ(a 8))h.
Definition window W R (a:env) cap S H K:=Board.window W R cap(a 11)(a 0)(a 1)(a 10)(a 3)(a 9)Zero(a 5)S H K.
Definition board W R a h:=window W R a(ceiling a h).
Definition label (a:env) y u:=tj(a 16)(ext(ext(a 1)(a 4))(a 13))y u.
Definition result W S H a h y u:=MeasuredRow.pack(Board.Q W(ceiling a h))S(Board.V W(ceiling a h))H(label a y u)(ceiling a h).
Definition key(a:env):=SymbolicRules.root SymbolicRules.extend(ManuscriptStandaloneWeak.Site.regs a).
Definition seed(a:env):=cj(a 3)(ext(a 1)(a 4)).
Record prepared G (e a:env):Type:=Prepared {
 geometry:derives G(CutFrames.geometry e);
 ready:derives G(CutBranches.setup e);
 funding:derives G(Fees.conditions e);
 root_rows:derives G(ManuscriptFundedEntrance.Original.data e(a 2)(a 6));
 base_trace:derives G(Frame.layout true e(Prefix.next e(a 16)(a 13)(a 15)(a 4))
  (Prefix.tape e(a 16)(a 13)(a 15)(a 4))(cj(a 16)(ext(ext(e 13)(e 14))(a 15)))(seed a)(CutCodomain.context e));
 base_context:derives G(fact(e 6)(Succ(e 5))Context[Succ(a 2);ext(a 1)(a 4)]);
 stored:derives G(CutState.stored e(seed a)(key a)(Succ(a 8)));
 domain_offset:derives G(CutSpine.act_term false e Zero(Succ Zero)(a 9)(a 13))
}.
Theorem prepare G B R V0 H0 a cap S H K v
 (W:=price B)(e:=window W R a cap S H K)(D:ManuscriptStandaloneWeak.Site.rows G W R V0 H0 a)
 (src:derives G(model W R(Succ W)))(dim:derives G(Depth.model V0 H0))(vfits:derives G(Le V0 W))
 (inputs:forall i,i<17->derives G(Le(a i)B))
 (tabs:derives G(Three.models(e 5)(e 3)(e 19)S H K))
 (bank:derives G(ArithmeticOffsetSubstitutionSetup.conditions(Actions.small e v)))
: prepared G e a.
Proof.
 pose(funded:=Tiles.ready G W R cap S H K tabs).
 pose(fund:=and_left _ _ _ funded);pose(fees:=and_right _ _ _ funded).
 pose(dst:=and_left _ _ _ tabs);pose(height:=and_left _ _ _(and_right _ _ _ tabs));pose(off:=and_right _ _ _(and_right _ _ _ tabs)).
 pose(wb:=ArithmeticTermTowerBounds.increasing 1024 G W).
 pose(rawfloor:=and_left _ _ _(and_right _ _ _ fees)).
 pose(bq:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 1024 G(e 7))rawfloor).
 pose(wq:=transitive _ _ _ _ wb bq).
 pose(qv:=ArithmeticTermTowerBounds.increasing 256 G(e 5)).
 pose(BW:=ArithmeticTermTowerBounds.increasing 256 G B).
 pose(Bb:=transitive _ _ _ _ BW wb).
 pose(wv:=transitive _ _ _ _ wq qv).
 pose(hroom:=ArithmeticTermTowerBounds.monotone 256 G W(e 5)wq).
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact G W(e 5)R S op xs wq src dst).
 pose(move_height:=fun c h=>Carriers.height G V0 H0(e 3)H c h dim height(transitive _ _ _ _ vfits wv)).
 pose(syn:=fun i=>if Nat.ltb i 17 then a i else Zero).
 assert(small:Workspace.small G syn B).
 { intro i;unfold syn;destruct(Nat.ltb i 17)eqn:eq;[apply inputs,Nat.ltb_lt,eq|apply zero]. }
 pose(inner:=Workspace.pay G(ext(ext(Var 1)(Var 10))(Var 15))syn B ltac:(vm_compute;lia)small).
 pose(before:=Workspace.pay G(ext(Var 1)(Var 10))syn B ltac:(vm_compute;lia)small).
 pose(after:=Workspace.pay G(ext(Var 1)(Var 4))syn B ltac:(vm_compute;lia)small).
 assert(within:forall i,i<17->derives G(Le(a i)W))by(intros i hi;exact(transitive _ _ _ _ (inputs i hi)BW)).
 assert(within_b:forall i,i<17->derives G(Le(a i)(e 7)))by(intros i hi;exact(transitive _ _ _ _ (inputs i hi)Bb)).
 assert(geom:derives G(CutFrames.geometry e)).
 { apply and_intro.
   - apply(CutSpine.certify _ _ (CutAppBase.base e));[|exact(within 3 ltac:(lia))|exact before].
     intros [|[|[|[|[|i]]]]] idx;try lia;
       first[exact(within_b 3 ltac:(lia))|exact(transitive _ _ _ _ before wb)|exact(within_b 0 ltac:(lia))|
       exact(within_b 1 ltac:(lia))|exact(within_b 9 ltac:(lia))].
   - do 3 (apply and_intro;[apply eq_reflexivity|]);exact(and_intro _ _ _ wb off). }
 pose(setup:=and_intro _ _ _ fund(and_intro _ _ _ src(and_intro _ _ _ (ManuscriptStandaloneWeak.Site.typing D)
   (Original.from_tree _ _ _ _ _ _ _ src height hroom(ManuscriptStandaloneWeak.Site.typing D))))).
 pose(roots:=and_intro _ _ _ (ManuscriptStandaloneWeak.Site.dn D)(and_intro _ _ _ (ManuscriptStandaloneWeak.Site.ctx D)(and_intro _ _ _ (ManuscriptStandaloneWeak.Site.subject D)
   (and_intro _ _ _ (ManuscriptStandaloneWeak.Site.ds D)(ManuscriptStandaloneWeak.Site.grade D))))).
 pose(cnum:=copy _ _ (ManuscriptStandaloneWeak.Site.dn D));pose(snum:=copy _ _ (ManuscriptStandaloneWeak.Site.ds D)).
 pose(context:=ArithmeticContextConstructors.extension G(e 5)S(a 2)(a 1)(a 4)dst
   (copy _ _ (ManuscriptStandaloneWeak.Site.ctx D))(copy _ _ (ManuscriptStandaloneWeak.Site.sc D))
   (transitive _ _ _ _ (Workspace.pay G(invoke Context[Succ(Var 2);ext(Var 1)(Var 4)])syn B ltac:(vm_compute;lia)small)wq)).
 assert(subfee:derives G(Le(ArithmeticRawSubstitutionModelSyntax.target W)(e 5))).
 { eapply transitive;[apply Price.compacted|];eapply transitive;[|exact bq].
   apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. }
 pose(cancel:=Operations.cancel _ _ _ _ _ _ _ _ _ src dst subfee(ManuscriptStandaloneWeak.Site.subject D)(ManuscriptStandaloneWeak.Site.inner_scope D)(ManuscriptStandaloneWeak.Site.decl_shift D)).
 pose(one:=transitive _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero G(a 2)))
                      (Workspace.field _ _ _ _ _ 1(ManuscriptStandaloneWeak.Site.ds D))).
 pose(op:=Operations.offset _ e v _ _ _ src bank off(reflexive _ _)one(ManuscriptStandaloneWeak.Site.subject D)(copy _ _ (ManuscriptStandaloneWeak.Site.left_shift D))).
 pose(ns:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1(ManuscriptStandaloneWeak.Site.ds D))wb).
 pose(layout:=Prefix.layout G e(a 2)(a 16)(a 13)(a 15)(a 4)geom setup(within 16 ltac:(lia))inner
   cnum snum(copy _ _ (ManuscriptStandaloneWeak.Site.dd D))cancel(copy _ _ (ManuscriptStandaloneWeak.Site.left_shift D))context ns(within_b 2 ltac:(lia))
   (transitive _ _ _ _ after wb)(within_b 13 ltac:(lia))).
 pose(vv:=ManuscriptStandaloneWeak.Site.regs a).
 assert(xfit:Workspace.small G vv B).
 { intro i;unfold vv,ManuscriptStandaloneWeak.Site.regs;destruct(Nat.ltb i 9)eqn:eq;[apply Nat.ltb_lt in eq;apply inputs;lia|apply zero]. }
 pose(seed:=Symbolic.construct G(e 5)S(e 3)H B SymbolicRules.extend vv dst height xfit wq hroom
   (cnum,(copy _ _ (ManuscriptStandaloneWeak.Site.ctx D),(copy _ _ (ManuscriptStandaloneWeak.Site.sc D),(copy _ _ (ManuscriptStandaloneWeak.Site.grade D),(snum,tt)))))
   (copy _ _ (ManuscriptStandaloneWeak.Site.dec D))(move_height _ _ (ManuscriptStandaloneWeak.Site.measured_decl D))).
 pose(seedfits:=Workspace.pay G(SymbolicRules.root SymbolicRules.extend Var)vv B ltac:(vm_compute;lia)xfit).

 apply Prepared;first[exact geom|exact setup|exact fees|exact roots|exact layout|exact context|exact op|idtac].
 exact(and_intro _ _ _ (GraftBudget.raw G _ (Succ(a 8)) _ (transitive _ _ _ _ seedfits(transitive _ _ _ _ wb(ArithmeticTermTowerBounds.increasing 256 G(e 7)))))seed).
Qed.
Theorem at_board G B R V0 H0 a cap S H K v c h x t y u
 (W:=price B)(e:=window W R a cap S H K)(D:ManuscriptStandaloneWeak.Site.rows G W R V0 H0 a)
 (src:derives G(model W R(Succ W)))(dim:derives G(Depth.model V0 H0))(vfits:derives G(Le V0 W))
 (inputs:forall i,i<17->derives G(Le(a i)B))
 (tabs:derives G(Three.models(e 5)(e 3)(e 19)S H K))
 (bank:derives G(ArithmeticOffsetSubstitutionSetup.conditions(Actions.small e v)))
 (phase:prepared G e a)(allow:derives G(Le(ceiling a h)cap))
 (old:derives G(fact R(Succ W)Tree[c;tj(a 3)(ext(a 1)(a 9))x t]))
 (ht:derives G(Depth.tree V0 H0 c h))
 (xs:derives G(fact R(Succ W)Scope[Succ(a 2);x]))(ts:derives G(fact R(Succ W)Scope[Succ(a 2);t]))
 (sx:derives G(fact R(Succ W)Shift[Succ Zero;x;y]))(st:derives G(fact R(Succ W)Shift[Succ Zero;t;u])):
 derives G(MeasuredRow.pack(e 5)S(e 3)H(label a y u)(ceiling a h)).
Proof.
 pose(funded:=Tiles.ready G W R cap S H K tabs).
 pose(fund:=and_left _ _ _ funded);pose(fees:=and_right _ _ _ funded).
 pose(dst:=and_left _ _ _ tabs);pose(height:=and_left _ _ _(and_right _ _ _ tabs));pose(off:=and_right _ _ _(and_right _ _ _ tabs)).
 pose(wb:=ArithmeticTermTowerBounds.increasing 1024 G W).
 pose(rawfloor:=and_left _ _ _(and_right _ _ _ fees)).
 pose(bq:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 1024 G(e 7))rawfloor).
 pose(wq:=transitive _ _ _ _ wb bq).
 pose(qv:=ArithmeticTermTowerBounds.increasing 256 G(e 5)).
 pose(BW:=ArithmeticTermTowerBounds.increasing 256 G B).
 pose(Bb:=transitive _ _ _ _ BW wb).
 pose(wv:=transitive _ _ _ _ wq qv).
 pose(hroom:=ArithmeticTermTowerBounds.monotone 256 G W(e 5)wq).
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact G W(e 5)R S op xs wq src dst).
 pose(move_height:=fun c h=>Carriers.height G V0 H0(e 3)H c h dim height(transitive _ _ _ _ vfits wv)).
 pose(syn:=fun i=>if Nat.ltb i 17 then a i else Zero).
 assert(small:Workspace.small G syn B).
 { intro i;unfold syn;destruct(Nat.ltb i 17)eqn:eq;[apply inputs,Nat.ltb_lt,eq|apply zero]. }
 pose(inner:=Workspace.pay G(ext(ext(Var 1)(Var 10))(Var 15))syn B ltac:(vm_compute;lia)small).
 pose(before:=Workspace.pay G(ext(Var 1)(Var 10))syn B ltac:(vm_compute;lia)small).
 pose(after:=Workspace.pay G(ext(Var 1)(Var 4))syn B ltac:(vm_compute;lia)small).
 assert(within:forall i,i<17->derives G(Le(a i)W))by(intros i hi;exact(transitive _ _ _ _ (inputs i hi)BW)).
 assert(within_b:forall i,i<17->derives G(Le(a i)(e 7)))by(intros i hi;exact(transitive _ _ _ _ (inputs i hi)Bb)).
 destruct phase as [geom setup fees0 roots layout context saved op].
 pose(cnum:=copy _ _ (ManuscriptStandaloneWeak.Site.dn D));pose(snum:=copy _ _ (ManuscriptStandaloneWeak.Site.ds D)).
 pose(one:=transitive _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero G(a 2)))(Workspace.field _ _ _ _ _ 1(ManuscriptStandaloneWeak.Site.ds D))).
 pose(ns:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1(ManuscriptStandaloneWeak.Site.ds D))wb).
 pose(a':=Prefix.next e(a 16)(a 13)(a 15)(a 4)).
 pose(T:=Prefix.tape e(a 16)(a 13)(a 15)(a 4)).
 pose(T':=Below.tape e a' T(a 16)(a 9)(a 13)).
 pose(w:=Below.child e a' T(a 16)(a 9)(a 13)).
 pose(ext2:=Workspace.pay G(ext(ext(Var 1)(Var 4))(Var 13))syn B ltac:(vm_compute;lia)small).
 assert(basefit:forall i,i<5->derives G(Le(nth i[e 12;e 13;e 15;ext(e 13)(a 4);Succ Zero]Zero)(e 7))).
 { intros [|[|[|[|[|i]]]]] idx;try lia;first[exact(within_b 0 ltac:(lia))|exact(within_b 1 ltac:(lia))|
   exact(within_b 3 ltac:(lia))|exact(transitive _ _ _ _ after wb)|exact(transitive _ _ _ _ one wb)]. }
 pose(oldfit:=snd(fst(CutCodomain.label_fields _ _ _ _ _ _ _ _ old))).
 pose(trace:=Below.cross G e(a 2)(a 16)(a 9)(a 13)(a 15)(a 4)geom setup layout one basefit
   (within 3 ltac:(lia))oldfit cnum snum(copy _ _ (ManuscriptStandaloneWeak.Site.dd D))op(within_b 2 ltac:(lia))ns(within_b 16 ltac:(lia))(transitive _ _ _ _ ext2 wb)).
 assert(shiftfee:derives G(Le(ArithmeticShiftEnvelopes.limit W)(e 5))).
 { eapply transitive;[apply Price.shifted|]. eapply transitive;[|exact bq]. 
   apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. }
 pose(newsc:=ArithmeticShiftOutputScope.output_scope G W R(e 5)S(a 2)Zero(a 9)(a 13)src dst shiftfee(zero _ _)(ManuscriptStandaloneWeak.Site.subject D)(copy _ _ (ManuscriptStandaloneWeak.Site.left_shift D))).
 pose(ctx:=ArithmeticContextConstructors.extension G(e 5)S(Succ(a 2))(ext(a 1)(a 4))(a 13)dst context newsc
  (transitive _ _ _ _ (Workspace.pay G(invoke Context[Succ(Succ(Var 2));ext(ext(Var 1)(Var 4))(Var 13)])syn B ltac:(vm_compute;lia)small)wq)).
 pose(count:=ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero G(a 2))).
 pose(edgeX:=Action.write G e v(Succ(a 2))(Succ Zero)x y src bank off(reflexive _ _)one count xs(copy _ _ sx)).
 pose(edgeT:=Action.write G e v(Succ(a 2))(Succ Zero)t u src bank off(reflexive _ _)one count ts(copy _ _ st)).
 pose(Tfit:=Payment.tape _ true e a' T _ (and_left _ _ _(and_left _ _ _ layout))one wb
   (transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 261 1024 ltac:(lia) G(e 7))rawfloor)).
 assert(fit:forall i,i<13->derives G(Le(w i)(e 0))).
 { intros i idx;do 13(destruct i as [|i];[first[exact Tfit|eapply transitive;[|exact wq];first[apply within;lia|
    exact oldfit|exact one|exact ext2|exact inner|exact after]]|]);lia. }
 pose(fields:=fun i=>nth i[a 16;ext(ext(a 1)(a 4))(a 13);y;u]Zero).
 assert(smallOut:Workspace.small G fields W).
 { intros [|[|[|[|i]]]];first[exact(within 16 ltac:(lia))|exact ext2|exact(Workspace.field _ _ _ _ _ 2 sx)|
  exact(Workspace.field _ _ _ _ _ 2 st)|destruct i;apply zero]. }
 pose(lbl:=transitive _ _ _ _ (Workspace.pay G(tj(Var 0)(Var 1)(Var 2)(Var 3))fields W ltac:(vm_compute;lia)smallOut)
   (transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 256 1024 ltac:(lia) G W)bq)).
 exact(Below.run G e w T' _ (a 2)(a 6)c h x t y u _ (Succ(a 8))(Succ(Succ(a 2)))geom setup fees roots trace one fit
  (copy _ _ (ManuscriptStandaloneWeak.Site.dd D))ctx old(move_height _ _ ht)edgeX edgeT lbl saved allow).
Qed.
Theorem run G B R V0 H0 a S H K v c h x t y u
 (W:=price B)(e:=board W R a h S H K)(D:ManuscriptStandaloneWeak.Site.rows G W R V0 H0 a)
 (src:derives G(model W R(Succ W)))(dim:derives G(Depth.model V0 H0))(vfits:derives G(Le V0 W))
 (inputs:forall i,i<17->derives G(Le(a i)B))
 (tabs:derives G(Three.models(e 5)(e 3)(e 19)S H K))
 (bank:derives G(ArithmeticOffsetSubstitutionSetup.conditions(Actions.small e v)))
 (old:derives G(fact R(Succ W)Tree[c;tj(a 3)(ext(a 1)(a 9))x t]))
 (ht:derives G(Depth.tree V0 H0 c h))
 (xs:derives G(fact R(Succ W)Scope[Succ(a 2);x]))(ts:derives G(fact R(Succ W)Scope[Succ(a 2);t]))
 (sx:derives G(fact R(Succ W)Shift[Succ Zero;x;y]))(st:derives G(fact R(Succ W)Shift[Succ Zero;t;u])):
 derives G(result W S H a h y u).
Proof.
 exact(at_board _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D src dim vfits inputs tabs bank
  (prepare _ _ _ _ _ _ _ _ _ _ _ D src dim vfits inputs tabs bank)(reflexive _ _)old ht xs ts sx st).
Qed.
Print Assumptions prepare.
Print Assumptions at_board.
Print Assumptions run.
