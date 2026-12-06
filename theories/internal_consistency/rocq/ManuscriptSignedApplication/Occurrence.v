(** Descent through the subject child of every typing conversion preserves
    the selected full and marks. Heights come from the original measured row. *)
From Stdlib Require Import List Lia.
From ManuscriptSignedApplication Require Parts.
From ManuscriptTaggedProduct Require Principal.
From ManuscriptFormationGraph Require Children ProductRows.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptSourceStageTyping Require ProductFormation.
From ManuscriptGeneratedComparison Require ApplicationStep.
From ManuscriptArithmeticDecoration Require TagPackets SubjectTags Storage TagInductionRules RuleStorage.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticContextInsertionSyntax ArithmeticHornModelSubstitution ArithmeticCallArguments ArithmeticTreeDeductions ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticTypedSourceApplicationRules.
Import ListNotations ArithmeticTreeCodes.ArithmeticTreeCodes StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation ap:=(binary TApp).
Local Abbreviation rr e q xs:=(fact(e 1)(Succ(e 0))q xs).
Local Abbreviation tg e:=(SubjectTags.row(Storage.ceiling(e 0))(e 2)).
Local Abbreviation lo e p:=(DepthView.below(e 9)(e 10)p(Succ(e 11))).
Local Arguments CaseContext.fields {G e tags p d C s T x l k a b}.
Local Arguments SelectedNode.raw_root {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.tag_rows {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.children {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.full {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.labels {G W R V H p d C s T x l k a b}.
Lemma slot G V H c j key ps i p top (pos:nth_error ps i=Some p)
 (md:derives G(Depth.model V H))(root:derives G(Eq(pair_term j(pair_term key(codes ps)))c))
 (parent:derives G(DepthView.below V H c top)):derives G(DepthView.below V H p top).
Proof.
 eapply(Children.open_below _ _ _ _ _ _ parent);intros J f h m lt hr;rewrite DepthView.below_ren.
 pose proof(m _ root)as shape;cbn [rename_formula]in shape;rewrite !ArithmeticCallSyntax.pair_rename,ArithmeticTypedSourceApplicationRules.codes_rename in shape.
 pose proof(m _ md)as M;rewrite Depth.model_ren in M.
 pose(tree:=two_equal _ _ _ _ _ _ _ _ (ArithmeticEquality.symmetry _ _ _ shape)(eq_reflexivity _ _)hr).
 eapply Children.below_mono;[|exact(ArithmeticCallBounds.forget_successor _ _ _ lt)].
 eapply DepthView.child;[rewrite nth_error_map,pos;reflexivity|exact M|exact(DepthView.forest_of_node _ _ _ _ _ _ _ M tree)].
Qed.
Definition task (e:env)c T:=Imp(And(lo e c)(And(rr e Tree[c;tj(e 3)(e 4)(ap(e 5)(e 6))T])
 (tg e c(e 7)(e 8))))(ManuscriptSignedApplication.Parts.result e).
Definition schema (_:bool):=task(fun i=>Var(2+i))(Var 1)(Var 0).
Lemma instance_at e c v b:instance 1 schema b e c v=task e c(v 0).
Proof. unfold instance,schema,task,SubjectTags.row;cbn [subst_formula];rewrite ProductRows.below_sub,!fact_subst;try rewrite ManuscriptSignedApplication.Parts.applied;
 cbn [map subst_term];rewrite ProductRows.tj_sub,ArithmeticContextInsertionSyntax.binary_subst,TagPackets.ceiling_sub;reflexivity. Qed.
Definition funds:=And(model(Var 0)(Var 1)(Succ(Var 0)))(And TagPackets.ambient(Depth.model(Var 9)(Var 10))).
Lemma small b:bounded(schema b).
Proof. unfold schema,task,DepthView.below,Depth.tree,Depth.row;
 repeat first[apply bounded_imp|apply bounded_and|apply ManuscriptSignedApplication.Parts.small|apply fact_bounded|apply bounded_ex|constructor]. Qed.
Definition witness(a t:env)i:=nth i[t 7;binary TPi(a 4)(a 5);t 9;t 10;t 8;a 4;t 11;t 12]Zero.
Lemma step G e c b(F:derives G(subst_formula e funds))(I:derives G(past(both 1 schema)e c)):
 derives G(instance 1 schema b e c Var).
Proof.
 unfold funds in F;cbn [subst_formula]in F;rewrite ArithmeticHornModelSubstitution.original_model_subst,TagPackets.ambient_exact,Depth.model_sub in F.
 rewrite instance_at;apply imp_intro.
 match goal with |-derives (?A::G)_=>pose(held:=here G A);pose(old:=under _ A _ (and_left _ _ _ F));
 pose(tags:=under _ A _ (and_left _ _ _(and_right _ _ _ F)));pose(dim:=under _ A _ (and_right _ _ _(and_right _ _ _ F)));
 pose(past0:=under _ A _ I)end.
 pose(low:=and_left _ _ _ held). pose(rows:=and_right _ _ _ held).
 eapply(SelectedNode.inspect _ _ _ _ _ _ _ _ _ _ _ _ _ old tags(and_left _ _ _ rows)(and_right _ _ _ rows)).
 intros J f k a t move view;rewrite ManuscriptSignedApplication.Parts.moved.
 change(CaseContext.site J(act f e)((act f e)2)(rn f c)((act f e)3)((act f e)4)
  (ap((act f e)5)((act f e)6))(rn f(Var 0))((act f e)7)((act f e)8)k a t)in view.
 pose proof(move _ low)as cap;rewrite DepthView.below_ren in cap.
 pose proof(move _ dim)as M;rewrite Depth.model_ren in M.
 destruct k.
 1-4:apply false_elim;let E:=constr:(fst(snd(snd(CaseContext.fields view))))in
 first[eapply(ArithmeticTreeDeductions.unary_distinct _ TSort TApp);[discriminate|exact E]|
 eapply(ArithmeticTreeDeductions.unary_distinct _ TVar TApp);[discriminate|exact E]|
 eapply(ArithmeticTreeDeductions.unary_distinct _ TPi TApp);[discriminate|exact E]|
 eapply(ArithmeticTreeDeductions.unary_distinct _ TLam TApp);[discriminate|exact E]].
 - destruct(CaseContext.fields view)as [D [C [s _]]].
   pose(root:=SelectedNode.raw_root view).
   pose(P:=ApplicationStep.aligned _ _ _ _ _ _ _ _ _ _ _ (SelectedNode.children view 0 ltac:(cbn;lia))D C
    (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ s)).
   pose(Q:=ApplicationStep.aligned _ _ _ _ _ _ _ _ _ _ _ (SelectedNode.children view 1 ltac:(cbn;lia))D C
    (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ s)).
   pose(L:=SelectedNode.tag_rows view 0 _ eq_refl);pose(R:=SelectedNode.tag_rows view 1 _ eq_refl).
   pose(b0:=slot _ _ _ _ _ _ [t 7;t 8] 0 _ _ eq_refl M root cap).
   pose(b1:=slot _ _ _ _ _ _ [t 7;t 8] 1 _ _ eq_refl M root cap).
   apply(ManuscriptSignedApplication.Parts.put _ _ (witness a t)).
   + pose(grow:=RuleStorage.carrier J((act f e)0)).
     intros [|[|[|[|[|[|[|[|i]]]]]]]]h;try lia;
     first[exact(Payment.within _ _ _ _ _ 0 L)|exact(Payment.within _ _ _ _ _ 0 R)|
      exact(Payment.within _ _ _ _ _ 1 L)|exact(Payment.within _ _ _ _ _ 1 R)|
      exact(Payment.within _ _ _ _ _ 2 L)|exact(Payment.within _ _ _ _ _ 2 R)|
      exact(transitive _ _ _ _ (ProductFormation.classifier_bound _ _ _ _ _ _ _ _ P)grow)|
      exact(transitive _ _ _ _ (ProductFormation.classifier_bound _ _ _ _ _ _ _ _ Q)grow)].
   + unfold ManuscriptSignedApplication.Parts.data,ManuscriptSignedApplication.Parts.one;repeat first[exact P|exact Q|exact L|exact R|exact b0|exact b1|exact(SelectedNode.full view)|apply and_intro].
 - destruct(CaseContext.fields view)as [D [C [s _]]].
   pose(tree:=ApplicationStep.aligned _ _ _ _ _ _ _ _ _ _ _ (SelectedNode.children view 0 ltac:(cbn;lia))D C s).
   pose(tag:=ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)
     (SelectedNode.full view)(SelectedNode.labels view)(SelectedNode.tag_rows view 0 _ eq_refl)).
   pose(root:=SelectedNode.raw_root view).
   pose(strict:=Principal.strict _ _ _ _ _ 0 root).
   pose proof(move _ past0)as ih;rewrite past_ren in ih.
   pose(key:=fun _ : nat=>a 5).
   pose proof(BoundedWalk.child J 1 schema true(act f e)(rn f c)(t 7)key ih strict
    ltac:(intros i _;exact(ProductFormation.classifier_bound _ _ _ _ _ _ _ _ tree)))as next.
   rewrite instance_at in next. eapply imp_elim;[exact next|].
   exact(and_intro _ _ _ (slot _ _ _ _ _ _ [t 7;t 8] 0 _ _ eq_refl M root cap)(and_intro _ _ _ tree tag)).
Qed.
Definition frame W R H d D f u x l V K horizon (i:nat):=nth i[W;R;H;d;D;f;u;x;l;V;K;horizon]Zero.
Theorem from_tree G W R H c d D f u T x l V K h horizon (e:=frame W R H d D f u x l V K horizon)
 (raw:derives G(model W R(Succ W)))(tags:derives G(SubjectTags.model(Storage.ceiling W)H))(dim:derives G(Depth.model V K))
 (tree:derives G(fact R(Succ W)Tree[c;tj d D(ap f u)T]))(selected:derives G(SubjectTags.row(Storage.ceiling W)H c x l))
 (measured:derives G(Depth.tree V K c h))(paid:derives G(Le h horizon)):derives G(ManuscriptSignedApplication.Parts.result e).
Proof.
 assert(F:derives G(subst_formula e funds))by(unfold funds;cbn[subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,TagPackets.ambient_exact,Depth.model_sub;exact(and_intro _ _ _ raw(and_intro _ _ _ tags dim))).
 pose proof(all_elim _ _ c(BoundedWalk.all 1 schema funds small step G e F))as A0;rewrite prop_inst in A0.
 pose proof(BoundedWalk.read _ 1 schema true e c(fun _=>T)A0
  ltac:(intros i _;exact(ProductFormation.classifier_bound _ _ _ _ _ _ _ _ tree)))as item.
 rewrite instance_at in item;apply(imp_elim _ _ _ item).
 exact(and_intro _ _ _ (DepthView.put _ _ _ _ _ h(ArithmeticSuccessorDeductions.successor_monotone _ _ _ paid)measured)(and_intro _ _ _ tree selected)).
Qed.
Print Assumptions from_tree.
