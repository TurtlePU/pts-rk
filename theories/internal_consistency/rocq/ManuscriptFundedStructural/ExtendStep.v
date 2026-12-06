(** On the last physical binder, invert the destination Context to obtain
    both raw formation guards at the exact predecessor depth, then issue
    the old declaration's typing child on the restricted tape. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticContextSuccessorView ArithmeticNaturalFunctionality
 ArithmeticNaturalInjectivity ArithmeticBinaryConstructors ArithmeticNumericFiniteModel ArithmeticCheckerRules ArithmeticCallBounds
 ArithmeticCallSyntax ArithmeticHornInstanceSyntax ArithmeticTermTowerBounds.
From ManuscriptFundedStructural Require Stage Visible Previous Rank.
From ManuscriptFundedSource Require Bill.
From ManuscriptFundedDepth Require Depth.
From ManuscriptFundedApplication Require Payment Issued.
From ManuscriptCutTip Require Step TipState.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppView CutPlan CutAppChildren CutAppTips CutAppBase RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation node:=RuleGraph.extend.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation U:=(unary TSort).
Local Abbreviation row e op xs:=(fact(e 6)(Succ(e 5))op xs).
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Local Ltac guards:=unfold RuleGraph.guard;
 cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_extend make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas];
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst;cbn [map subst_term].
Definition fresh (z a:env):env:=fun i=>nth i[z 2;z 3;z 6;z 8;z 11;a 5;a 6]Zero.
Section Site.
Context {G mode e v s a ps n g tape w m}(D:Stage.data G node mode e v s a ps n g tape w m).
Context {j z x y T}(last:derives G(Eq(CutSpine.tip w)(CutSpine.next z)))
 (edge:derives G(CutSpine.link mode e z j x y))
 (trace:derives G(CutFrames.traces mode e(Previous.frame w z j)T(v 6))).
Let oldguard:=Stage.guard D.
Let src:=Visible.context G mode e w(a 3)(ext(a 1)(a 4))(v 3)(Stage.syntax D).
Let align i hi:=TipState.coordinate G w(Step.next z)i hi last.
Let parts:=and_right _ _ _ edge.
Let prev:=(Previous.frame w z j).
Let raw:=Stage.dest D.
Let dstN:derives G(row e Natural[z 2;z 6]).
Proof. part parts. Defined.
Let dstS:derives G(row e Natural[z 8;Succ(z 6)]).
Proof. part parts. Defined.
Let srcN:derives G(row e Natural[z 0;z 5]).
Proof. part parts. Defined.
Let srcS:derives G(row e Natural[z 7;Succ(z 5)]).
Proof. part parts. Defined.
Let rank:derives G(fact(e 2)(Succ(e 1))Natural[a 5;a 6]).
Proof. pose proof oldguard as h;revert h;guards;intro h;part h. Defined.
Let oldN:derives G(fact(e 2)(Succ(e 1))Natural[a 0;a 2]).
Proof. pose proof oldguard as h;revert h;guards;intro h;part h. Defined.
Let oldS:derives G(fact(e 2)(Succ(e 1))Natural[a 3;Succ(a 2)]).
Proof. pose proof oldguard as h;revert h;guards;intro h;part h. Defined.
Let same_ext:=ArithmeticEquality.transitivity _ _ _ _ (and_left _ _ _(and_right _ _ _ src))(align 1 ltac:(lia)).
Let source_ctx:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ same_ext.
Let source_ty:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ same_ext.
Lemma source_depth:derives G(Eq(a 0)(z 0)).
Proof.
 pose(code:=ArithmeticEquality.transitivity _ _ _ _ (and_left _ _ _ src)(align 0 ltac:(lia))).
 pose(H:=two_equal _ _ _ _ _ _ _ _ code(eq_reflexivity _ _)(Stage.copy D _ _ oldS)).
 pose(succ_eq:=ArithmeticNaturalFunctionality.natural_unique G _ _ _ _ _ raw H srcS).
 pose(eq:=imp_elim _ _ _ (arithmetic _ _ (successor_injective _ _))succ_eq).
 exact(ArithmeticNaturalInjectivity.natural_injective G _ _ _ _ _ raw
 (two_equal _ _ _ _ _ _ _ _(eq_reflexivity _ _)eq(Stage.copy D _ _ oldN))srcN).
Qed.
Let dv:=ArithmeticNaturalFunctionality.natural_unique G _ _ _ _ _ raw
 (two_equal _ _ _ _ _ _ _ _(align 2 ltac:(lia))(eq_reflexivity _ _)(Stage.num D))dstS.
Let ctx:=ArithmeticContextSuccessorView.children G _ _ (z 6)(z 3)(z 11)raw
 (two_equal _ _ _ _ _ _ _ _ dv(align 3 ltac:(lia))(Stage.context_row D)).
Let prior:=CutAppTips.certified _ _ _ _ _ _(Stage.geometry D)(Stage.setup D)trace.
Let small i hi:=CutAppBase.field G e prev i hi prior.
Let base_price:=transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 256 G(e 7))(Stage.price D).
Let prevnat:=two_equal _ _ _ _ _ _ _ _ source_depth(eq_reflexivity _ _)oldN.
Let depth:=Depth.from_frame G mode e prev T(v 6)n(a 2)(Stage.setup D)(Stage.geometry D)trace
 (and_left _ _ _(Stage.roots D))(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(Stage.roots D)))))prevnat.
Lemma fields:forall i,i<13->derives G(Le(prev i)(e 0)).
Proof.
 intros [|[|[|[|[|[|i]]]]]] hi;[ | | | | | |exact(Stage.fields D (S(S(S(S(S(S i)))))) ltac:(lia))].
 1-2:eapply transitive;[first[exact(small 0 ltac:(lia))|exact(small 1 ltac:(lia))]|exact(Stage.less D)].
 1-3:eapply transitive;[first[exact(small 2 ltac:(lia))|exact(small 3 ltac:(lia))|exact(small 4 ltac:(lia))]|exact base_price].
 exact(transitive _ _ _ _ (Depth.crossings depth)(Stage.less D)).
Qed.
Lemma fit:Workspace.small G(fresh z a)(e 7).
Proof.
 intros [|[|[|[|[|[|[|i]]]]]]];unfold fresh;cbn[nth];try solve[destruct i;apply zero].
 - exact(small 2 ltac:(lia)).
 - exact(small 3 ltac:(lia)).
 - exact(transitive _ _ _ _(ArithmeticNumericFiniteModel.natural_value_bound _ _ _ _ _ raw(and_left _ _ _ dstN)(and_right _ _ _ dstN))(small 2 ltac:(lia))).
 - exact(left_equality _ _ _ _ (align 2 ltac:(lia))(Stage.tip_bound D 2 ltac:(lia))).
 - pose(bound:=left_equality _ _ _ _ (align 3 ltac:(lia))(Stage.tip_bound D 3 ltac:(lia))).
   exact(transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticBinaryConstructors.second_bound G GExtend(z 3)(z 11)))bound).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 rank)(Stage.wb D)).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 rank)(Stage.wb D)).
Qed.
Definition replay h (pred:derives G(Eq(Succ h)s)):CutPlan.plan G Frame.rel mode e v s node a ps.
Proof.
 refine(CutPlan.Replay G Frame.rel mode e v s node a ps(fresh z a)h pred _ fit _ (eq_reflexivity _ _) _).
 - apply ArithmeticEquality.symmetry;eapply ArithmeticEquality.transitivity;[exact(and_right _ _ _(and_right _ _ _ src))|].
   apply ArithmeticBinaryConstructors.binary_equal;first[exact(align 2 ltac:(lia))|exact(align 3 ltac:(lia))].
 - guards;repeat first[exact dstN|exact(and_left _ _ _ ctx)|exact(and_right _ _ _ ctx)|exact(Stage.copy D _ _ rank)|exact dstS|apply eq_reflexivity|apply and_intro].
 - intros i goal idx;pose(out:=CutAppChildren.goal_budget G e node(fresh z a)fit(Stage.price D)i goal idx).
   destruct i as [|[|i]];try discriminate;inversion idx;subst goal.
   pose(child:=Stage.children D 0 ltac:(cbn;lia)).
   eapply(Issued.port G mode e v s T _ _ _ (Stage.ready D)(Stage.setup D)(Stage.same D)(Stage.less D)).
   eapply(ManuscriptFundedApplication.Ports.child G mode e v prev T(z 6)_ _ _ _ _ _ _
     source_depth source_ctx(Stage.less D)trace fields (Payment.tape _ _ _ _ _ _ trace(Depth.crossings depth)(Stage.wb D)(and_left _ _ _(Bill.paid _ _ (Stage.geometry D)(Stage.fees D)))) dstN(and_left _ _ _ ctx)(fst child)(snd child)out).
   + eapply(CutAppView.left _ mode e prev _ _ _ source_ty);part parts.
   + exact(Rank.action G mode e prev T(v 6)n g(a 2)(a 5)(a 6)(Stage.setup D)(Stage.geometry D)(Stage.fees D)(Stage.roots D)trace prevnat rank).
Defined.
End Site.
Print Assumptions replay.
