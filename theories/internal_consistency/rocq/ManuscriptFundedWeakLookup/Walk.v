From ManuscriptFundedWeakLookup Require Import Funds Extensions.
From ManuscriptFormationGraph Require Import CutFrames CutAppTips CutAppBase CutAppDescent CutCodomain CutBranches.
From ManuscriptCutContext Require Path.
From ManuscriptFundedDepth Require Depth DepthRows Tape.
From ManuscriptFundedLookup Require Tape.
From PTSrk.SelfConsistency Require Import ArithmeticNaturalFunctionality ArithmeticModelCarrier.
From ManuscriptFundedWeakLookup Require State.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation L:=and_left. Local Abbreviation R:=and_right.
Local Abbreviation old e:= (fact(e 2)(Succ(e 1))). Local Abbreviation recv e:=(fact(e 6)(Succ(e 5))).
Definition params(e w v:env)n X M:=fields[e 1;e 2;e 5;e 6;X;M;n;w 7;e 13]v.
Section AtTip.
Context G (e w:env) T seed n0 n m
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))
 (tr:derives G(CutFrames.traces false e w T seed))
 (root:derives G(old e Natural[e 12;n0]))(succ:derives G(old e Natural[e 15;Succ n0]))
 (depth:derives G(old e Natural[w 0;n]))(current:derives G(recv e Natural[w 2;m])).
Let pre:=CutAppTips.prefix w. Let start:=CutAppTips.borrowed e w.
Let hist:=R _ _ _(R _ _ _ tr).
Let cross:=L _ _ _(R _ _ _ tr).
Let wb:derives G(Le(e 1)(e 7)). Proof. component geo. Qed.
Let path0:=L _ _ _ hist. Let path1:=R _ _ _ hist.
Let cert:=CutAppBase.tip _ true _ _ _ _ _ (L _ _ _ geo)path0.
Let first_fit:=Path.root_price G e(CutAppBase.base e)(L _ _ _ geo)wb.
Lemma start_fit:derives G(Le(CutSpine.tip start)(CutSpine.word e)).
Proof.
 pose(op:=two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _) (L _ _ _(R _ _ _(R _ _ _ geo)))(L _ _ _(R _ _ _(R _ _ _ setup)))).
 pose(args:=CutCodomain.label_fields _ _ _ _ _ _ _ _ op).
 apply CutAppDescent.tip_paid;intros [|[|[|[|[|j]]]]] lt;try lia.
 3:exact(CutAppBase.field _ _ pre 2 ltac:(lia)cert).
 3:exact(CutAppBase.field _ _ pre 3 ltac:(lia)cert).
 all:eapply transitive;[|exact wb];first[exact(fst(fst args))|exact(snd(fst args))|exact cross].
Qed.
Lemma depths:derives G(And(Eq n(Add n0(w 5)))(Eq m(Add(Add n0(w 7))(w 5)))).
Proof.
 pose(src:=L _ _ _(R _ _ _ setup));pose(dst:=L _ _ _(L _ _ _ setup)).
 assert(room:derives G(Le(CutSpine.word e)(e 5)))by component(L _ _ _ setup).
 pose(wq:=transitive _ _ _ _ wb(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 _ _)room)).
 pose(lift:=fun d v (r:derives G(old e Natural[d;v]))=>ArithmeticModelCarrier.original_fact G(e 1)(e 5)(e 2)(e 6)Natural[d;v] wq src dst r).
 pose(b:=and_intro _ _ _ dst room).
 pose(a:=and_intro _ _ _ (lift _ _ succ)(and_intro _ _ _ (lift _ _ root)(eq_reflexivity G Zero))).
 pose(c:=ManuscriptFundedDepth.Tape.decoded G true e(w 6)(w 7)(CutAppBase.base e)pre (Succ n0)n0 Zero b first_fit a path0).
 pose(init:=and_intro _ _ _ (lift _ _ root)(and_intro _ _ _ (L _ _ _(R _ _ _ c))(eq_reflexivity G(w 7)))).
 pose(d:=ManuscriptFundedDepth.Tape.decoded G false e T(w 5)start w n0(Add n0(w 7))(w 7)b start_fit init path1).
 apply and_intro;[exact(ArithmeticNaturalFunctionality.natural_unique G _ _ _ _ _ dst(lift _ _ depth)(L _ _ _ d))|
 exact(ArithmeticNaturalFunctionality.natural_unique G _ _ _ _ _ dst current(L _ _ _(R _ _ _ d)))].
Qed.
Theorem mapped v X M (p:=params e w v n0 X M)(fund:derives G(Funds.funds e p))
 (ctx:derives G(old e Context[n;w 1]))(dest:derives G(fact M(Succ X)Context[m;w 3])):
 derives G(ManuscriptFundedWeakLookup.State.mapping p(w 1)(w 3)(w 5)(w 7)).
Proof.
 assert(init:derives G(Digit.holds(ManuscriptFundedWeakLookup.State.test true)p(CutAppBase.base e)Zero)).
 { rewrite ManuscriptFundedWeakLookup.State.literal;apply imp_intro,under;apply ArithmeticOffsetPrefixLookup.identity;[exact(Funds.lookup_ready _ _ _ fund)|].
   exact(transitive _ _ _ _ (Funds.source_in G p)(ArithmeticOffsetSubstitutionCarrier.source_to_target _ _(Funds.bank _ _ _ fund))). }
 pose(pc:=Tape.walk G true Funds.given(ManuscriptFundedWeakLookup.State.test true)e p (w 6)(w 7)(CutAppBase.base e)pre
  (ManuscriptFundedWeakLookup.State.small true)(ManuscriptFundedWeakLookup.State.respects _ )Extensions.prefix fund first_fit cross path0 init).
 rewrite ManuscriptFundedWeakLookup.State.literal in pc.
 assert(begin:derives G(Digit.holds(ManuscriptFundedWeakLookup.State.test false)p start Zero)).
 { rewrite ManuscriptFundedWeakLookup.State.literal;apply and_intro;[apply eq_reflexivity|]. apply imp_intro,imp_intro.
   eapply imp_elim;[apply under,under,pc|].
   eapply Funds.depth_eq;[apply arithmetic,addition_zero|apply here]. }
 pose(info:=Depth.from_frame G false e w T seed n0 n setup geo tr root succ depth).
 pose(a:=Tape.walk G false Funds.given(ManuscriptFundedWeakLookup.State.test false)e p T(w 5)start w
   (ManuscriptFundedWeakLookup.State.small false)(ManuscriptFundedWeakLookup.State.respects _)Extensions.active fund start_fit(Depth.crossings info)path1 begin).
 rewrite ManuscriptFundedWeakLookup.State.literal in a. pose(d:=depths).
 eapply imp_elim;[eapply imp_elim;[exact(R _ _ _ a)|exact(Funds.depth_eq _ _ _ _ _ _ (L _ _ _ d)ctx)]|
 exact(Funds.depth_eq _ _ _ _ _ _ (R _ _ _ d)dest)].
Qed.
End AtTip.
Print Assumptions mapped.
