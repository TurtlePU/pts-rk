(** Install the declaration and execute the weak visit on a fresh replay board. *)
From Stdlib Require Import List Lia PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticRawSubstitutionModelSyntax ArithmeticContextConstructors ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors ArithmeticTermTowerBounds
 ArithmeticOffsetSubstitutionSetup ArithmeticSuccessorDeductions ArithmeticCallSyntax ArithmeticModelCarrier.
From ManuscriptStandaloneWeak Require Site Operations Fixed Prefix.
From ManuscriptShiftInduction Require Selected Walk Borrowed.
From ManuscriptFormationDepth Require SymbolicRules Symbolic.
From ManuscriptFormationOperator Require Tiles Carriers.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppBase CutCollect MeasuredRow.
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
(** The first 21 registers belong to the physical replay.  The observer can
    keep shared models in the higher registers throughout the induction. *)
Definition extended W R a S H O (extra:nat->term) i:=
 if Nat.ltb i 21 then Fixed.env W R a S H O i else extra i.

Theorem at_formation G K X extra B R V0 H0 a S H O v
 (W:=price B)(e:=extended W R a S H O extra)
 (cheap:bounded K)(observe:Walk.observations K X)(facts:derives G(subst_formula e X))(D:ManuscriptStandaloneWeak.Site.rows G W R V0 H0 a)
 (src:derives G(model W R(Succ W)))(dim:derives G(Depth.model V0 H0))(vfits:derives G(Le V0 W))
 (inputs:forall i,i<17->derives G(Le(a i)B))
 (tabs:derives G(Three.models(e 5)(e 3)(e 19)S H O))
 (bank:derives G(ArithmeticOffsetSubstitutionSetup.conditions(Actions.small e v))):
 derives G(Selected.answer K e(a 11)(Site.orig a)(Site.out a)(Site.height a)).
Proof.
 pose(funded:=Tiles.ready G W R(ManuscriptStandaloneWeak.Site.height a)S H O tabs).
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
 pose(ty:=Operations.offset _ e v _ _ _ src bank off(reflexive _ _)one(ManuscriptStandaloneWeak.Site.classifier D)(copy _ _ (ManuscriptStandaloneWeak.Site.right_shift D))).
 pose(ns:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1(ManuscriptStandaloneWeak.Site.ds D))wb).
 pose(layout:=Prefix.layout G e(a 2)(a 16)(a 13)(a 15)(a 4)geom setup(within 16 ltac:(lia))inner
   cnum snum(copy _ _ (ManuscriptStandaloneWeak.Site.dd D))cancel(copy _ _ (ManuscriptStandaloneWeak.Site.left_shift D))context ns(within_b 2 ltac:(lia))
   (transitive _ _ _ _ after wb)(within_b 13 ltac:(lia))).
 pose(x:=ManuscriptStandaloneWeak.Site.regs a).
 assert(xfit:Workspace.small G x B).
 { intro i;unfold x,ManuscriptStandaloneWeak.Site.regs;destruct(Nat.ltb i 9)eqn:eq;[apply Nat.ltb_lt in eq;apply inputs;lia|apply zero]. }
 pose(seed:=Symbolic.construct G(e 5)S(e 3)H B SymbolicRules.extend x dst height xfit wq hroom
   (cnum,(copy _ _ (ManuscriptStandaloneWeak.Site.ctx D),(copy _ _ (ManuscriptStandaloneWeak.Site.sc D),(copy _ _ (ManuscriptStandaloneWeak.Site.grade D),(snum,tt)))))
   (copy _ _ (ManuscriptStandaloneWeak.Site.dec D))(move_height _ _ (ManuscriptStandaloneWeak.Site.measured_decl D))).
 pose(seedfits:=Workspace.pay G(SymbolicRules.root SymbolicRules.extend Var)x B ltac:(vm_compute;lia)xfit).
 pose(stored:=and_intro _ _ _ (GraftBudget.raw G _ (Succ(a 8)) _
   (transitive _ _ _ _ seedfits(transitive _ _ _ _ wb(ArithmeticTermTowerBounds.increasing 256 G(e 7)))))
   (and_intro _ _ _ (and_left _ _ _ seed)(and_right _ _ _ seed))).
 exact(Borrowed.run G K X e (Prefix.next e(a 16)(a 13)(a 15)(a 4))
  (Prefix.tape e(a 16)(a 13)(a 15)(a 4)) _ _ _ (a 2)(a 6)(a 13)(a 14)(a 12)
  (SymbolicRules.root SymbolicRules.extend x)(Succ(a 8))cheap observe facts geom setup fees roots
  layout one op ty (move_height _ _ (Site.measured D)) stored (reflexive _ _)).
Qed.
Print Assumptions at_formation.
