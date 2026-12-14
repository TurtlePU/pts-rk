(** Keep the two physical child keys when reading the principal product.
    The principal may have been reconstructed from a converted formation. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalApplication Require Principal.
From ManuscriptFullCutOperator Require Witness Rows.
From ManuscriptFormationGraph Require RuleGraph CutClause MeasuredGraft GraftBudget ProductRows Children.
From ManuscriptFormationOperator Require Carriers.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptMeasuredBinder Require Bank.
From ManuscriptWholePair Require Schema.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptHeightEquality Require Resources.
From ManuscriptSourceTyping Require FormationSites.
From ManuscriptArithmeticDecoration Require TagInduction SubjectTags Storage RuleStorage TagPackets.
From ManuscriptTraceRegularity Require Trace.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors
 ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticTypedSourceApplicationRules ArithmeticTypedVariable ArithmeticTermTowerBounds ArithmeticModelCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation tr:=Schema.trace.
Local Abbreviation rr e q xs:=(fact(tr e 1)(Succ(tr e 0))q xs).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation U:=(unary TSort).
Definition code a w:=RuleGraph.digit RuleGraph.product(Rows.registers a w)[w 6;w 7].
Definition body(fn:bool)(a:env):=a(if fn then 5 else 4).
Definition depth(fn:bool)(a w:env):=if fn then w 0 else a 0.
Definition ctx(fn:bool)(a:env):=if fn then ext(a 1)(a 4) else a 1.
Definition ix(fn:bool)(w:env):=w(if fn then 7 else 6).
Definition rank(fn:bool)(w:env):=w(if fn then 3 else 2).
Definition grade(fn:bool)(w:env):=w(if fn then 5 else 4).
Record data G e a b w :Type:=Data {
 child:forall k,derives G(rr e Tree[ix k w;tj(depth k a w)(ctx k a)(body k a)(U(rank k w))]);
 lower:forall k,derives G(DepthView.below(tr e 18)(tr e 19)(ix k w)(Succ(b 7)));
 nat_rank:forall k,derives G(rr e Natural[rank k w;grade k w]);
 parent:derives G(rr e Tree[code a w;tj(a 0)(a 1)(pi(a 4)(a 5))(U(w 9))]);
 measured:derives G(Depth.tree(tr e 18)(tr e 19)(code a w)(Succ(b 7)));
 parent_rank:derives G(rr e Natural[w 9;w 8]);
 maximum:derives G(rr e Maximum[Succ(w 4);w 5;w 8]);
 numeral:derives G(rr e Natural[a 0;w 1]);
 next:derives G(rr e Natural[w 0;Succ(w 1)]);
 horizon:le G(Succ(b 7))(tr e 8)
}.
Lemma from_witness G e a b w W R V H(world:Schema.world G e)
 (old:derives G(model W R(Succ W)))(height:derives G(Depth.model V H))
 (room:le G(Bank.width W)(tr e 0))(inc:le G V(tr e 18))(clock:le G(Succ(b 7))W)(span:le G(Succ(b 7))(tr e 8))
 (view:derives G(Witness.data(Rows.frame W R V H a b)w)):data G e a b w.
Proof.
 pose(entry:=Agreement.entry _ _ _ world). pose(tables:=and_left _ _ _(and_right _ _ _ entry)).
 pose(main:=Resources.original _ _ tables). pose(dim:=Resources.depth _ _ tables).
 assert(xfee:le G(Workspace.price(tr e 0))(tr e 18))by(do 7 eapply and_right;exact entry).
 pose(P:=Principal.parent G W R V H a b w _ _ _ _ old height main dim room inc xfee clock view).
 pose(copy:=fun k xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ k xs
  (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 1024 G W)room)old main).
 pose(F:=and_left _ _ _ view);pose(M:=and_right _ _ _ view).
 unfold ProductRows.data in F;unfold Witness.rest in M;cbn [ArithmeticClauseInvariant.formulas] in F,M.
 Local Ltac pick h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in pick r].
 constructor;try exact span;try exact(and_left _ _ _ P);try exact(and_right _ _ _ P).
 all:try intros [];first[solve[eapply copy;first[pick F|pick M]]|eapply Principal.below;[exact height|exact dim|exact inc|pick F]].
Qed.
Lemma code_ren a w f:rn f(code a w)=code(act f a)(act f w).
Proof.
 unfold code,RuleGraph.digit,MeasuredGraft.digit,GraftBudget.node;rewrite !ArithmeticCallSyntax.pair_rename,ArithmeticTypedSourceApplicationRules.codes_rename,
  CutClause.key_ren,CutClause.label_ren.
 reflexivity.
Qed.
Lemma moved G J f e a b w(m:mv G J f)(st:data G e a b w):data J(act f e)(act f a)(act f b)(act f w).
Proof.
 destruct st as [child lower num parent measured rank mx dep nx span].
 constructor;try exact(m _ span).
 - intros [].
   all: first[pose proof(m _ (child true))as v;rewrite fact_rename in v;cbn[map]in v;
     rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in v;
     unfold ctx in v;rewrite ArithmeticBinaryConstructors.binary_rename in v;exact v|
    pose proof(m _ (child false))as v;rewrite fact_rename in v;cbn[map]in v;
     rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in v;exact v].
 - intros [];[pose proof(m _ (lower true))as v|pose proof(m _ (lower false))as v];rewrite DepthView.below_ren in v;exact v.
 - intros [];[pose proof(m _ (num true))as v|pose proof(m _ (num false))as v];rewrite fact_rename in v;exact v.
 - pose proof(m _ parent)as v;rewrite fact_rename in v;cbn[map]in v;rewrite code_ren,ArithmeticTypedSourceTreeViews.tj_rename,
    ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in v;exact v.
 - pose proof(m _ measured)as v;unfold Depth.tree in v;rewrite DepthView.row_ren,code_ren in v;exact v.
 - pose proof(m _ rank)as v;rewrite fact_rename in v;exact v.
 - pose proof(m _ mx)as v;rewrite fact_rename in v;exact v.
 - pose proof(m _ dep)as v;rewrite fact_rename in v;exact v.
 - pose proof(m _ nx)as v;rewrite fact_rename in v;exact v.
Qed.
Print Assumptions from_witness.
