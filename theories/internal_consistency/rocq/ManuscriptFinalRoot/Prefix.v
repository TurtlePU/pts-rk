(** At every physical empty-context typing occurrence the original guard
    already contains the zero numeral. Install the empty six telescope in
    the caller's table and discharge the measured lookup contract. *)
From Stdlib Require Import List Lia.
From ManuscriptWholeRoot Require Writer.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptFaithfulMeasured Require Empty Contract.
From ManuscriptFormationGraph Require CutCodomain.
From ManuscriptArithmeticDecoration Require TagPackets Storage SubjectTags RuleStorage.
From ManuscriptArithmeticElaboration Require NumericFormation.
From ManuscriptArithmeticTyping Require TypingRows TypingProgram HeadFacts.
From ManuscriptHeightEquality Require Formation.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticNumericFiniteModel ArithmeticTypedSourceApplicationRules
 ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews ArithmeticQuantifierBlocks.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation empty:=HeadFacts.empty.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Arguments SelectedNode.original_judgment {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.

Lemma zero_at G W R V tags c t T x l(raw:derives G(model W R(Succ W)))
 (tagger:derives G(SubjectTags.model V tags))(tree:derives G(fact R(Succ W)Tree[c;tj(nc 0)empty t T]))
 (tag:derives G(SubjectTags.row V tags c x l)):derives G(fact R(Succ W)Natural[Zero;Zero]).
Proof.
 eapply(SelectedNode.inspect _ _ _ _ _ _ _ _ _ _ _ _ _ raw tagger tree tag).
 intros J f k a b m seen;rewrite fact_rename.
 pose(eq:=SelectedNode.original_judgment seen);rewrite SelectedNode.judgment in eq.
 destruct(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ eq)as [d _].
 pose(num:=two_equal _ _ _ _ _ _ _ _ d(eq_reflexivity _ _)(CaseContext.number _ _ _ _ _(SelectedNode.premises seen))).
 pose proof(m _ raw)as src;rewrite model_rename in src.
 assert(is_zero:derives J(Eq(a 2)Zero)).
 { eapply forward;[apply arithmetic,order_zero|]. exact(ArithmeticNumericFiniteModel.natural_value_bound J _ _ _ _ src(and_left _ _ _ num)(and_right _ _ _ num)). }
 exact(two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)is_zero num).
Qed.
Lemma telescope G z R H b(six:derives G(TypingProgram.model z R(Succ z)H))
 (fee:le G(Workspace.price b)z):derives G(fact H(Succ z)Children[Zero;empty;empty]).
Proof.
 pose(a:=fun _ : nat=>Zero).
 eapply(TypingRows.install _ _ _ _ _ TypingProgram.ctx_nil a);
 [exact six|intros;apply zero|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|].
 change(le G(subst_term a(NumericFormation.request TypingProgram.ctx_nil))z).
 apply(NumericFormation.price G TypingProgram.ctx_nil a b z(fun _=>zero G b)).
 eapply transitive;[|exact fee]. apply ArithmeticTermTowerBounds.height_monotone;abstract(vm_compute;lia).
Qed.
