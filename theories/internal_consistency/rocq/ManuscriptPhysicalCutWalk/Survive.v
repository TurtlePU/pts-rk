(** A surviving variable uses its actual destination lookup. Its range test
    follows from that lookup in the destination context. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedVariable Require View ContextChild Pricing.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedSource Require Fees.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppTips CutAppBase CutBranches CutPlan RuleGraph.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticCallSyntax ArithmeticHornInstanceSyntax
 ArithmeticTypedSourceApplicationRules ArithmeticNumericFiniteModel ArithmeticFusedLookupIndex ArithmeticPairDeductions
 ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation node:=RuleGraph.variable.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row e op xs:=(fact(e 6)(Succ(e 5))op xs).
Definition fresh(w:env)m code j:env:=fun i=>nth i[w 2;w 3;m;Zero;code;j;w 17]Zero.
From PTSrk.SelfConsistency Require Import ArithmeticIndexBump.
From ManuscriptFullCutWalk Require Site History.
From ManuscriptFullCutObserver Require Seal Tables Handler.
From ManuscriptFundedDepth Require Depth.
From ManuscriptFundedVariable Require Visit CutLookup.
From ManuscriptFundedStructural Require Stage.
From ManuscriptPhysicalCutWalk Require Plan.
Record evidence G mode e v a ps b:Type:=Facts {
 label:derives G(Eq(RuleGraph.label node b)(v 3)); fits:Workspace.small G b(e 7);
 guard:derives G(RuleGraph.guard(e 5)(e 6)node b);tests:derives G(RuleGraph.tests node b);
 ports:ManuscriptFullCutWalk.Site.ports G mode e v node a ps b
}.
Theorem from_lookup G mode e v s a ps w tape m h code j
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))(fees:derives G(Fees.conditions e))
 (state:derives G(CutState.ready Frame.rel mode e v s))(fields:forall i,i<19->le G(w i)(e 0))
 (trace:derives G(CutFrames.traces mode e w tape(v 6)))(seen:derives G(View.images mode e w a(v 3)))
 (num:derives G(row e Natural[w 2;m]))(ctx:derives G(row e Context[m;w 3]))
 (old:derives G(View.guard(e 1)(e 2)a))(crossed:le G(w 5)(e 1))
 (kids:CutPlan.source_children G e v ps(RuleGraph.kids node a))(step:derives G(Eq(Succ h)s))
 (changed:derives G(Eq(w 16)(unary TVar code)))(index:derives G(row e Natural[code;j]))
 (lookup:derives G(row e Lookup[w 3;j;w 17])):evidence G mode e v a ps(fresh w m code j).
Proof.
 pose(dst:=and_left _ _ _(and_left _ _ _ setup)).
 pose(rng:=ArithmeticFusedLookupIndex.bound _ _ _ _ _ _ _ dst ctx lookup).
 pose(tip:=CutAppTips.certified _ _ _ _ _ _ geo setup trace).
 pose(d:=CutAppBase.field _ _ w 2 ltac:(lia)tip);pose(D:=CutAppBase.field _ _ w 3 ltac:(lia)tip).
 destruct(Pricing.wires G mode e w a tape(v 6)(v 3)setup geo fees trace old seen)as [subject classifier].
 pose(written:=left_equality _ _ _ _ changed subject).
 pose(ic:=transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _(ArithmeticPairDeductions.right_bound G(atom TVar)code))written).
 pose(value:=fun x y (r:derives G(row e Natural[x;y]))=>ArithmeticNumericFiniteModel.natural_value_bound
   G _ _ x y dst(and_left _ _ _ r)(and_right _ _ _ r)).
 pose(md:=transitive _ _ _ _(value _ _ num)d);pose(ij:=transitive _ _ _ _(value _ _ index)ic).
 constructor.
 - eapply ArithmeticEquality.transitivity;[eapply ArithmeticTypedSourceApplicationRules.tj_equal;[apply eq_reflexivity|apply eq_reflexivity|apply ArithmeticEquality.symmetry;exact changed|apply eq_reflexivity]|].
   exact(ArithmeticEquality.symmetry _ _ _(and_left _ _ _(and_right _ _ _(and_right _ _ _ seen)))).
 - intros [|[|[|[|[|[|[|i]]]]]]];unfold fresh;cbn[nth];first[exact d|exact D|exact md|exact ic|exact ij|exact classifier|apply zero|destruct i;apply zero].
 - unfold RuleGraph.guard;cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_variable
    make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas].
   rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst;cbn[map subst_term].
   repeat first[exact num|exact ctx|exact index|exact lookup|apply eq_reflexivity|apply and_intro].
 - exact(and_intro _ _ _ rng(eq_reflexivity _ _)).
 - intros [|i] child at_child;[|destruct i;discriminate];inversion at_child;subst child.
   exact(ContextChild.port G mode e v s w tape a _ m setup geo fees state fields trace crossed seen num ctx(fst(kids 0 ltac:(cbn;lia)))).
Qed.
Print Assumptions from_lookup.
Theorem at_site G e v s a ps n g tape w m
 (D:Stage.data G node true e v s a ps n g tape w m)
 (site:ManuscriptFullCutWalk.Site.site G Tables.X true e v s node a ps)
 (past:derives G(History.past Seal.observer e s)) h code j
 (pred:derives G(Eq(Succ h)s))(bump:derives G(ArithmeticIndexBump.bump(w 5)j(a 5)))
 (changed:derives G(Eq(w 16)(unary TVar code)))(num:derives G(row e Natural[code;j])):
 derives G(ManuscriptShiftInduction.Selected.answer(Seal.observer true)e(v 0)(v 1)(v 3)s).
Proof.
 pose(lookup:=CutLookup.at_site _ _ _ _ _ _ _ _ _ _ _ _ D bump).
 destruct(from_lookup G true e v s a ps w tape m h code j
  (Stage.setup D)(Stage.geometry D)(Stage.fees D)(Stage.ready D)(Stage.fields D)(Stage.history D)
  (Visit.seen D)(Stage.num D)(Stage.context_row D)(Visit.orig D)(Depth.crossings(Visit.decoded D))
  (Stage.children D)pred changed num lookup)as [lab small gd tst port].
 pose(level:=two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(Depth.alignment(Visit.decoded D))(and_left _ _ _(Visit.orig D))).
 exact(Plan.graft G Seal.observer Tables.X true e v s node a ps site past _ _ pred lab small gd tst port
 (Handler.survivor _ _ _ _ _ _ _ n(w 5)site gd(and_left _ _ _(Stage.roots D))level bump)).
Qed.
Print Assumptions at_site.
