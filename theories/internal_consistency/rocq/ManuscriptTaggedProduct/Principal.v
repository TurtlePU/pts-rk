From Stdlib Require Import List Lia.
From ManuscriptTaggedProduct Require Parts.
From ManuscriptComparisonNodes Require SelectedNode NodeView TaggedNode.
From ManuscriptComparisonCases Require CaseContext BinderSelected.
From ManuscriptSourceStageTyping Require ApplicationPair.
From ManuscriptSourceTyping Require ProductLift FormationSites.
From ManuscriptGeneratedComparison Require ApplicationStep.
From ManuscriptArithmeticDecoration Require SubjectTags Storage RuleStorage.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptObservationCost Require Payment.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticCheckerRules ArithmeticBinaryConstructors ArithmeticCallCongruence ArithmeticPairDeductions
 ArithmeticCallBounds ArithmeticClauseInvariant ArithmeticHornProofs ArithmeticCallSyntax ArithmeticHornInstanceSyntax ArithmeticSuccessorDeductions.
Import ArithmeticTreeCodes.ArithmeticTreeCodes ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation pc:=SubjectTags.product_case.
Local Abbreviation cv:=SubjectTags.conversion_case.
Local Abbreviation row e op xs:=(fact(e 1)(Succ(e 0))op xs).
Local Abbreviation site G e c T:= (CaseContext.site G e(e 2)c(e 3)(e 4)(pi(e 5)(e 6))T(e 7)(e 8)).
Local Arguments SelectedNode.raw_root {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.tag_rows {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.children {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.labels {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Local Arguments CaseContext.fields {G e tags p d C s T x l k a b}.
Lemma strict G c j key ps i (shape:derives G(Eq(pair_term j(pair_term key(codes ps)))c)):
 derives G(Le(Succ(nth i ps Zero))c).
Proof. eapply right_equality;[exact shape|]. eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,RuleStorage.component|].
 eapply transitive;[apply ArithmeticPairDeductions.right_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]. Qed.
Definition witnesses (a t:nat->term)i:=nth i[a 3;a 2;a 6;a 7;a 8;a 9;t 7;t 8;t 9;t 10;t 11;t 12]Zero.
Theorem product G e c T a t (v:site G e c T pc a t)(cap:derives G(Le c(e 9))):derives G(Parts.result e).
Proof.
 pose(orig:=SelectedNode.premises v).
 pose(nums:=ProductLift.numbers G(e 0)(e 1)a orig).
 destruct(CaseContext.fields v)as [dep [ctx [prod cls]]].
 pose(X:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ prod).
 pose(Y:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ prod).
 pose(P:=ApplicationStep.aligned _ _ _ _ _ _ _ _ _ _ _ (SelectedNode.children v 0 ltac:(cbn;lia)) dep ctx X).
 pose(Q:=ApplicationStep.aligned G (e 0)(e 1)(t 8)(a 3)(binary GExtend(a 1)(a 4))(a 5)(unary TSort(a 7))(a 3)(binary GExtend(e 4)(e 5))(e 6) (SelectedNode.children v 1 ltac:(cbn;lia))
 (eq_reflexivity _ _)(ArithmeticBinaryConstructors.binary_equal _ _ _ _ _ _ ctx X)Y).
 pose(L:=SelectedNode.tag_rows v 0 _ eq_refl). pose(R:=SelectedNode.tag_rows v 1 _ eq_refl).
 pose(na:=and_left _ _ _ nums). pose(nb:=and_left _ _ _(and_right _ _ _ nums)).
 pose(raw:=SelectedNode.raw_root v).
 pose(strict0:=fun i=>transitive _ _ _ _ (strict _ _ _ _ _ i raw)cap).
 assert(n:derives G(row e Natural[e 3;a 2]))by exact(two_equal _ _ _ _ _ _ _ _ dep(eq_reflexivity _ _)(CaseContext.number _ _ _ _ _ orig)).
 assert(ds:derives G(row e Natural[a 3;Succ(a 2)])).
 { pose proof(SelectedNode.premises v)as grd;rename orig into original;rename grd into orig;unfold FormationSites.premises in orig;cbv beta iota zeta delta [ClauseView.clause ArithmeticCheckerRules.rule_product ArithmeticHornProofs.premises make map ArithmeticClauseInvariant.values ArithmeticClauseInvariant.formulas] in orig.
 rewrite !ArithmeticCallSyntax.invoke_subst,!ArithmeticHornInstanceSyntax.predicate_inst in orig.
 let rec pick h:=first[exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in pick r]in pick orig. }
 pose(K:=BinderSelected.product_data _ _ _ _ _ _ _ _ _ _ _ _ v).
 apply(Parts.put G e(witnesses a t)).
 - pose(grow:=RuleStorage.carrier G(e 0)).
   pose(field:=fun op xs i (f:derives G(row e op xs))=>transitive _ _ _ _ (Payment.within _ _ _ _ _ i f)grow).
   intros [|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]] h;try lia.
   all:first[exact(field _ _ 0 ds)|exact(field _ _ 1 n)|exact(field _ _ 0 na)|exact(field _ _ 0 nb)|exact(field _ _ 1 na)|exact(field _ _ 1 nb)|
     exact(field _ _ 0 P)|exact(field _ _ 0 Q)|exact(Payment.within _ _ _ _ _ 1 L)|exact(Payment.within _ _ _ _ _ 2 L)|
     exact(Payment.within _ _ _ _ _ 1 R)|exact(Payment.within _ _ _ _ _ 2 R)].
 - unfold Parts.data;cbn [ArithmeticClauseInvariant.formulas].
   repeat first[exact(ArithmeticEquality.symmetry _ _ _ K)|exact(ArithmeticEquality.symmetry _ _ _(SelectedNode.labels v))|
     exact n|exact ds|exact na|exact nb|exact P|exact Q|exact L|exact R|exact(strict0 0)|exact(strict0 1)|apply eq_reflexivity|apply and_intro].
Qed.
Print Assumptions product.
