(** The local induction for a shifted operand asks only for typed query
    transfer at a matched original occurrence. Both descendants, their
    bounds and both numeric grades follow from the physical rows. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOffsetShiftProgram ArithmeticBinaryConstructors ArithmeticScopeViews ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticRankStampShiftFrame ArithmeticRankedOccurrenceInduction ArithmeticRankedSubstitutionNodeData ArithmeticUniformRankedNodes ArithmeticUniformStampObservers
 ArithmeticFusedOccurrenceCopyTreeView ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyInduction
 ArithmeticFusedOccurrenceCopyNodes ArithmeticFusedOccurrenceCopyShiftActive ArithmeticFusedOccurrenceCopyShiftChildren ArithmeticFusedOccurrenceCopyShiftPrices
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyShiftLayer.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation fs:=(nat->term). Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation tables:=ArithmeticFusedOccurrenceCopyShiftPrices.tables.
Local Abbreviation active:=ArithmeticFusedOccurrenceCopyShiftActive.active. Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation answers:=ArithmeticFusedOccurrenceCopyMotive.answers.
Local Abbreviation back:=ArithmeticFusedOccurrenceCopyNodes.backward. Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation pack:=(ArithmeticFusedOccurrenceCopyInduction.pack 6). Local Abbreviation tag:=ArithmeticFusedOccurrenceCopyTreeView.tag.
Local Abbreviation nx:=ArithmeticFusedOccurrenceCopyTreeView.next. Local Abbreviation wt:=ArithmeticFusedOccurrenceCopyTreeView.mark.
Local Abbreviation moved:=ArithmeticFusedOccurrenceCopyShiftActive.moved. Local Abbreviation scoped:=ArithmeticFusedOccurrenceCopyShiftActive.scoped.
Record location G Q p a b v (s:fs) n f x cap fg fh xg xh cut:=Location{
 current:derives G(entry(pars p)(s 0)(s 1)(source(shape b v)s)(stamp(shape b v)s)(grade(shape b v)s)(flag(shape b v)));
 current_children:data G(shape b v)(pars p)s;
 old_tree:derives G(good Q p n(binary(tag b v)f x)(stamp(shape b v)s));
 old_left:derives G(entry(pars p)cap n f(s 4)fg fh);old_right:derives G(entry(pars p)cap(nx b n)x(s 5)xg xh);
 depth:derives G(Eq(s 1)(Add n(a 5)));inside:derives G(Le cut n);
 moved_left:derives G(moved(pack p a)cut f(s 2));moved_right:derives G(moved(pack p a)(nx b cut)x(s 3));
 target_scope:derives G(scoped(pack p a)(s 1)(source(shape b v)s))
}.
Definition route G Q p (b v:bool)(s:fs)n f x xg:Type:=
 if b then if v then back G Q p n(binary TLam f x)(stamp(Binder true)s)(s 1)(source(Binder true)s)(stamp(Binder true)s) else unit
 else derives G(Imp(key Q true p n f(s 4)xg(s 10))(key Q true p(s 1)(s 2)(s 4)xg(s 10))).
Definition header Q p (b v:bool)(s:fs):=if b then if v then answers Q p(s 1)(source(Binder true)s)(stamp(Binder true)s)(source(Binder true)s)(stamp(Binder true)s) else Eq Zero Zero
 else key Q true p(s 1)(s 2)(s 4)(s 7)(s 10).
Definition goal Q p a b v (s:fs):=And(And(active Q(pack p a)(s 1)(s 2)(s 4))(active Q(pack p a)(nx b(s 1))(s 3)(s 5)))(header Q p b v s).
Lemma goal_ren Q p a b v s f:rename_formula f(goal Q p a b v s)=goal Q(ren f p)(ren f a)b v(ren f s).
Proof.
 unfold goal;cbn [rename_formula];rewrite !ArithmeticFusedOccurrenceCopyShiftActive.active_ren.
 rewrite !(ArithmeticFusedOccurrenceCopyShiftActive.active_ext Q _ (pack(ren f p)(ren f a)) _ _ _ (ArithmeticFusedOccurrenceCopyInduction.pack_ren 6 p a f)).
 f_equal;[destruct b;reflexivity|];destruct b,v;unfold header,answers,key;first[rewrite ArithmeticFusedOccurrenceCopyRequests.responds_ren,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename;reflexivity|rewrite ArithmeticRankedOccurrenceInduction.test_rename;reflexivity|reflexivity].
Qed.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition at_node G Q p a b v s n f x cap fg fh xg xh cut (M:derives G(tables p a))
 (L:location G Q p a b v s n f x cap fg fh xg xh cut)(R:route G Q p b v s n f x xg):derives G(goal Q p a b v s).
Proof.
 destruct L as [parent kids prior oldl oldr depth0 inside0 l r sc].
 assert (data0:derives G(And(active Q(pack p a)(s 1)(s 2)(s 4))(active Q(pack p a)(nx b(s 1))(s 3)(s 5)))).
 { eapply (ArithmeticFusedOccurrenceCopyShiftChildren.children G Q p a b v(s 1)n f x(s 2)(s 3)(s 4)(s 5)(grade(shape b v)s)(s 10)cap fg xg fh xh cut);
  [get M|destruct b,v;exact prior|exact oldl|exact oldr|exact depth0|exact inside0|exact l|exact r|destruct b,v;exact sc]. }
 apply and_intro;[exact data0|].
 pose (mode:=ArithmeticFusedOccurrenceCopyShiftChildren.node b v).
 pose (scopes:=ArithmeticScopeViews.node_children G mode(a 0)(a 1)(s 1)(s 2)(s 3)ltac:(get M)ltac:(destruct b,v;exact sc)).
 destruct b,v.
 - eapply (ArithmeticFusedOccurrenceCopyShiftPrices.lambda G Q p a n(s 1) f x(s 2)(s 3)(s 11)(s 10)(s 4)(s 5)cap xg xh(s 0)(s 7)(s 9)(s 6)(s 8)(flag(Binder true))cut);
   [exact M|exact prior|exact oldr|exact parent|exact(fst kids)|exact(snd kids)|exact r|get scopes|exact R].
 - apply eq_reflexivity.
 - eapply (ArithmeticFusedOccurrenceCopyShiftPrices.application G Q p a n(s 1)f x(s 2)(s 3)(s 4)(s 5)cap xg xh(s 0)(s 7)(s 8)(s 10)cut);
   [exact M|exact prior|exact oldr|exact(snd kids)|exact r|get scopes|exact R].
 - eapply (ArithmeticFusedOccurrenceCopyShiftPrices.application G Q p a n(s 1)f x(s 2)(s 3)(s 4)(s 5)cap xg xh(s 0)(s 7)(s 8)(s 10)cut);
   [exact M|exact prior|exact oldr|exact(snd kids)|exact r|get scopes|exact R].
Defined.
Definition unpack G Q p a b v s (G0:derives G(goal Q p a b v s)):ArithmeticFusedOccurrenceCopyInduction.layer G Q(ArithmeticFusedOccurrenceCopyShiftActive.motive Q)6 p a b v s.
Proof. split;[apply and_intro;apply or_right;[eapply and_left;eapply and_left;exact G0|destruct b,v;eapply and_right;eapply and_left;exact G0]|destruct b,v;first[exact tt|eapply and_right;exact G0]]. Defined.
Definition routes G Q p a:=forall K f P A,ext G K f->(forall i,P i=rn f(p i))->(forall i,A i=rn f(a i))->
 forall b v s n fn x cap fg fh xg xh cut,location K Q P A b v s n fn x cap fg fh xg xh cut->route K Q P b v s n fn x xg.
Definition lift G Q p a K f(mv:ext G K f)(H:routes G Q p a):routes K Q(ren f p)(ren f a).
Proof.
 intros J g P A move ep ea;eapply H with(f:=fun i=>g(f i));[exact (ArithmeticRankedOccurrenceInduction.compose G K J f g mv move)|intro i;rewrite ep;unfold ren;apply rename_term_comp|intro i;rewrite ea;unfold ren;apply rename_term_comp].
Defined.
End ArithmeticFusedOccurrenceCopyShiftLayer.
Print Assumptions ArithmeticFusedOccurrenceCopyShiftLayer.at_node.
