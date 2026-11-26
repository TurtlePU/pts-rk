(** Constructor obligations for the first substituted classifier. Children
    either have an inherited operand certificate or an authenticated entry
    for the next step of bounded induction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticFactTransport
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampShiftFrame ArithmeticRankedSubstitutionNodeData ArithmeticRankedOccurrenceInduction ArithmeticUniformRankedNodes
 ArithmeticSelectedStampWitness ArithmeticSelectedLambdaComparison ArithmeticFusedOccurrenceCopyTreeView ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyPrices ArithmeticFusedOccurrenceCopyRequests
 ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyMatch ArithmeticFusedOccurrenceCopyShiftLayer ArithmeticFusedOccurrenceCopyInduction
 ArithmeticFusedSelectedOperandLookup ArithmeticFusedSelectedIndexedBasis ArithmeticFusedSelectedIndexedActivation ArithmeticFusedSelectedIndexedApplication ArithmeticFusedSelectedIndexedBinder ArithmeticFusedSelectedIndexedRetained ArithmeticFusedSelectedQuerySource ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedIndexedLayer.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness
 ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation Q:=(ArithmeticFusedOccurrenceCopyShiftQuery.motive ArithmeticFusedSelectedOperandLookup.motive). Local Abbreviation good:=(ArithmeticFusedOccurrenceCopyTreeLive.good Q).
Local Abbreviation active:=ArithmeticFusedSelectedIndexedActivation.entry. Local Abbreviation header:=(ArithmeticFusedOccurrenceCopyShiftLayer.header Q). Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation old:=ArithmeticFusedOccurrenceCopyMatch.old_rule. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation input:=ArithmeticFusedSelectedIndexedActivation.contents. Local Abbreviation state:=ArithmeticFusedSelectedIndexedBasis.basis. Local Abbreviation nx:=ArithmeticFusedOccurrenceCopyTreeView.next.
Definition child A V p n t l:=Or(good p n t l)(active A V n t l).
Definition goal A V p b v (s:fs):=And(And(child A V p(s 1)(s 2)(s 4))(child A V p(nx b(s 1))(s 3)(s 5)))(header p b v s).
Lemma goal_ren A V p b v s f:rename_formula f(goal A V p b v s)=goal(rn f A)(rn f V)(rr f p)b v(rr f s).
Proof.
 unfold goal,child;cbn [rename_formula];rewrite !ArithmeticFusedOccurrenceCopyTreeLive.good_ren,!ArithmeticFusedSelectedIndexedRetained.active_ren.
 f_equal;[destruct b;reflexivity|];destruct b,v;unfold header,ArithmeticFusedOccurrenceCopyMotive.answers,ArithmeticFusedOccurrenceCopyRequests.key;
 first[rewrite ArithmeticFusedOccurrenceCopyRequests.responds_ren,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename;reflexivity|rewrite ArithmeticRankedOccurrenceInduction.test_rename;reflexivity|reflexivity].
Qed.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Theorem inherited G A V p b v s (M:derives G(model_at(pars p)))(H:derives G(good p(s 1)(source(shape b v)s)(stamp(shape b v)s)))(kids:data G(shape b v)(pars p)s):derives G(goal A V p b v s).
Proof.
 pose(D:=ArithmeticFusedOccurrenceCopyTreeLive.children G Q p b v(s 1)(s 2)(s 3)(s 4)(s 5)(grade(shape b v)s)(s 10)ltac:(destruct b,v;exact H)).
 pose(R:=ArithmeticFusedOccurrenceCopyTreeLive.origin _ _ _ _ _ _ H). apply and_intro;[apply and_intro;apply or_left;get D|].
 destruct b,v;first[apply eq_reflexivity|eapply and_right;exact R|eapply ArithmeticFusedOccurrenceCopyPrices.read_entry;[exact M|exact(snd kids)|eapply and_left;exact R]].
Qed.
Theorem matched G X Z P w p A B h0 rootT b v ov (s o:fs) E a c x T
 (H:state G X Z P w p A B h0 rootT)(S:derives G(input X Z P w(o 1)E a c(s 1)x(source(old b v ov)o)(stamp(old b v ov)o)(source(shape b v)s)(stamp(shape b v)s)T(grade(old b v ov)o)(flag(old b v ov))))
 (ed:derives G(Eq(o 0)Zero))(before:data G(old b v ov)(src X)o)(after:data G(shape b v)(pars p)s):derives G(goal A(cap X w)p b v s).
Proof.
 destruct b.
 - assert(rows:derives G(ArithmeticFusedSelectedIndexedBinder.outputs A(cap X w)(s 1)(s 2)(s 4)(s 3)(s 5))).
   { eapply (ArithmeticFusedSelectedIndexedRetained.binder G X Z P w p A B h0 rootT(o 1)E a c(s 1)x(o 2)(o 3)(o 4)(o 5)(grade(old true v ov)o)(o 10)(s 2)(s 3)(s 4)(s 5)(grade(shape true v)s)(s 10)v T(grade(old true v ov)o)(flag(old true v ov))(o 6)(o 8)(o 7)(o 9));
     [exact H|destruct v;exact S|destruct v; (eapply ArithmeticFactTransport.transport;[|exact(fst before)])|destruct v; (eapply ArithmeticFactTransport.transport;[|exact(snd before)])];
     repeat first[split|apply eq_reflexivity|exact ed|exact tt]. }
   apply and_intro;[apply and_intro;apply or_right;get rows|destruct v;[apply ArithmeticFusedOccurrenceCopyCanonicalQuery.response|apply eq_reflexivity]].
 - assert(rows:derives G(ArithmeticFusedSelectedIndexedApplication.combined A X w p(s 1)(s 2)(s 4)(s 3)(s 5)(s 7)(s 10))).
   { eapply (ArithmeticFusedSelectedIndexedRetained.application G X Z P w p A B h0 rootT(o 1)E a c(s 1)x(o 2)(o 3)(stamp(old false v ov)o)(s 2)(s 3)(s 4)(s 5)(s 10)T(grade(old false v ov)o)(flag(old false v ov))(s 0)(s 6)(first_flag(shape false v)s)(s 7)(s 8));
     [exact H|destruct v,ov;exact S|destruct v;exact(fst after)|destruct v;exact(snd after)]. }
   apply and_intro;[apply and_intro;apply or_right;[eapply and_left;eapply and_left;exact rows|eapply and_right;eapply and_left;exact rows]|eapply and_right;exact rows].
Qed.
Definition unpack G A V p b v s (H:derives G(goal A V p b v s)):ArithmeticFusedOccurrenceCopyInduction.layer G Q ArithmeticFusedSelectedIndexedActivation.motive 2 p(ArithmeticFusedSelectedIndexedActivation.fields A V)b v s.
Proof. split;[destruct b,v;eapply and_left;exact H|destruct b,v;first[exact tt|eapply and_right;exact H]]. Defined.
End ArithmeticFusedSelectedIndexedLayer.
Print Assumptions ArithmeticFusedSelectedIndexedLayer.matched.
