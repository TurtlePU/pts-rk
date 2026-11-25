(** Sorted variable observations at arbitrary substitution depth. The literal
    raw step determines its output. A fresh or older variable re-enters by
    the destination lookup, and a selected variable by the lifted typing. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedModelSyntax ArithmeticTypingOffsetParameters ArithmeticProjectedBinderWeakening ArithmeticProjectedBinderBudget ArithmeticProjectedBinderOffsets
 ArithmeticOffsetOutputObserver ArithmeticProductEndpointTyping ArithmeticSelectedCodomainLeaves ArithmeticSortEndpointTyping ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation ArithmeticLambdaWorkerProfile
 ArithmeticParallelNormalEndpoint ArithmeticOperationLeaves ArithmeticTypingLeafValues ArithmeticTypedSourceLeafPackets.
From PTSrk.SelfConsistency Require Import ArithmeticTypingOffsetModels ArithmeticVariableEndpointTyping ArithmeticSubstitutionVariableValues ArithmeticProjectedSortedHeads ArithmeticParallelPassBounds ArithmeticTypedSourceSuperReplayHeight ArithmeticModelCarrier.
Module ArithmeticProjectedSortedVariables.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation alloc:=ArithmeticProjectedBinderBudget.allocation.
Local Abbreviation rn:=rename_term.
Local Abbreviation ren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation srcRen:=ArithmeticHereditaryNormalSetup.rename_parameters.
Local Abbreviation dst F:=(HereditaryNormalParameters (out_bound F)(out_aux_bound F) Zero Zero (out_original F)(out_aux F) Zero Zero).
Local Abbreviation full F T A:=(HereditaryNormalParameters (out_bound F)(out_aux_bound F) Zero (ArithmeticTypedModelSyntax.entry_limit Zero)(out_original F)(out_aux F) T A).
Local Abbreviation raw P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation extend:=(binary GExtend).
Local Abbreviation typed:=ArithmeticProjectedBinderWeakening.typed.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf.
Local Abbreviation fr:=ArithmeticParallelPassObservation.frame.
Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix.
Local Abbreviation width:=ArithmeticProjectedBinderBudget.depth.
Local Opaque iterate.
Local Ltac fields:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Local Abbreviation var:=(unary TVar).
Local Abbreviation wb:=ArithmeticParallelPassBounds.raw.
Local Abbreviation rad v:=(iterate 475 v).
Local Ltac mv m H rw:=let k:=fresh in pose proof (m _ H) as k;rewrite rw in k;exact k.
Definition lift_raw G F v R op xs (M:derives G (alloc F v)) (O:derives G (model (wb v) R (Succ(wb v))))
 (Y:derives G (fact R (Succ(wb v)) op xs)):derives G (raw (dst F) op xs).
Proof.
 eapply ArithmeticModelCarrier.original_fact;[|exact O|eapply ArithmeticTypingOffsetModels.target_original;eapply and_left;exact M|exact Y].
 eapply transitive;[apply ArithmeticTypedSourceSuperReplayHeight.syntax|eapply transitive;[apply (height_monotone 232 942);lia|eapply and_left;exact (ArithmeticOffsetOutputObserver.space _ _ _ M)]].
Qed.
Definition finish G F v n D x V c y z q r (M:derives G (alloc F v)) (T:derives G (typed (dst F) n D x V)) (CV:derives G (Eq V (srt c)))
 (E:derives G (Eq y x)) (Q:derives G (fr q)) (H:derives G (pre (q 0)(q 5) n y z r)):derives G (typed (dst F) n D z (srt c)).
Proof.
 eapply (ArithmeticOffsetOutputObserver.observe G F v);[exact M|];intros J f ta en m mf.
 rewrite ArithmeticProjectedBinderWeakening.typed_ren,ArithmeticArgumentPruning.unary_rename.
 pose proof (m _ T) as tt;rewrite ArithmeticProjectedBinderWeakening.typed_ren in tt.
 pose proof (m _ CV) as cv;cbn [rename_formula] in cv;rewrite ArithmeticArgumentPruning.unary_rename in cv.
 pose proof (ArithmeticProjectedSortedHeads.fixed J (full (ren f F) ta en)(ArithmeticParallelPassObservation.ren f q)(rn f n)(rn f y)(rn f z)(rn f r)(rn f x) mf ltac:(mv m Q ArithmeticParallelPassObservation.frame_rename) (and_right _ _ _ tt)(m _ E) ltac:(mv m H ArithmeticLambdaWorkerProfile.prefix_rename)) as zz.
 pose proof (symmetry _ _ _ zz) as ez;apply and_intro;eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ tt)| |exact (and_right _ _ _ tt)];fields.
Qed.
Definition variable G F v n D a i c (M:derives G (alloc F v)) (N:derives G (Le n (rad v))) (D0:derives G (Le D (rad v)))
 (A:derives G (Le a (rad v))) (C:derives G (Le (srt c)(rad v))) (W:derives G (wf (dst F) n D)) (NV:derives G (raw (dst F) Natural [a;i]))
 (L:derives G (raw (dst F) Lookup [D;i;srt c])) (I:derives G (Le (Succ i) n)):derives G (typed (dst F) n D (var a)(srt c)).
Proof.
 eapply (ArithmeticOffsetOutputObserver.observe G F v);[exact M|];intros J f ta en m mf.
 rewrite ArithmeticProjectedBinderWeakening.typed_ren,!ArithmeticArgumentPruning.unary_rename.
 pose proof (m _ M) as mm;rewrite ArithmeticProjectedBinderBudget.allocation_ren in mm;pose proof (ArithmeticOffsetOutputObserver.space _ _ _ mm) as wide.
 pose proof (m _ C) as cc;cbn [rename_formula] in cc;rewrite iterate_rename,ArithmeticArgumentPruning.unary_rename in cc.
 pose proof (ArithmeticVariableEndpointTyping.room J (rn f n)(rn f D)(rn f a)(srt(rn f c))(rad (rn f v)) ltac:(change (derives J (Le (rn f n)(rad (rn f v))));pose proof (m _ N) as t;cbn [rename_formula] in t;rewrite iterate_rename in t;exact t)
 ltac:(pose proof (m _ D0) as t;cbn [rename_formula] in t;rewrite iterate_rename in t;exact t)
 ltac:(pose proof (m _ A) as t;cbn [rename_formula] in t;rewrite iterate_rename in t;exact t) cc) as room.
 eapply (ArithmeticVariableEndpointTyping.at_code J (full (ren f F) ta en) (rn f n)(rn f D)(rn f a)(rn f i)(srt (rn f c))(iterate 942 (rn f v)));
 [exact mf|pose proof (m _ W) as ww;unfold wf,ArithmeticNormalizedFacts.fact in ww;rewrite fact_rename in ww;exact ww|mv m NV fact_rename| |exact (m _ I)|eapply transitive;[exact room|rewrite <-(iterate_add 256 475);apply (height_monotone 731 942);lia]|eapply and_left;exact wide|eapply and_right;exact wide].
 pose proof (m _ L) as l;rewrite fact_rename in l;cbn [map] in l;rewrite ArithmeticArgumentPruning.unary_rename in l;exact l.
Qed.
Module InOutput.
Section Cut.
Variables (G:list formula) (F:ArithmeticTypingOffsetParameters.parameters) (v n D a c k x y z r:term) (q:nat->term).
Hypotheses (M:derives G (alloc F v))
 (Y:derives G (raw (dst F) Substitute [k;x;var a;y])) (Q:derives G (fr q)) (H:derives G (pre (q 0)(q 5) n y z r)).
Local Definition out:=Y.
Local Definition original:=ArithmeticTypingOffsetModels.target_original _ _ (and_left _ _ _ M).
Theorem selected V (N:derives G (raw (dst F) Natural [a;k])) (T:derives G (typed (dst F) n D x V)) (CV:derives G (Eq V (srt c))):
 derives G (typed (dst F) n D z (srt c)).
Proof. eapply finish;[exact M|exact T|exact CV|exact (ArithmeticSubstitutionVariableValues.selected_value _ _ _ _ _ _ _ original N out)|exact Q|exact H]. Qed.
Hypotheses (N0:derives G (Le n (rad v))) (D0:derives G (Le D (rad v))) (C0:derives G (Le (srt c)(rad v))) (W:derives G (wf (dst F) n D)).
Theorem below i (A:derives G (Le a (rad v))) (N:derives G (raw (dst F) Natural [a;i])) (B:derives G (Le (Succ i) k)) (I:derives G (Le (Succ i) n)) (L:derives G (raw (dst F) Lookup [D;i;srt c])):
 derives G (typed (dst F) n D z (srt c)).
Proof.
 eapply finish;[exact M|exact (variable _ _ _ _ _ _ _ _ M N0 D0 A C0 W N L I)|apply eq_reflexivity|exact (ArithmeticSubstitutionVariableValues.below_value _ _ _ _ _ _ _ _ original N B out)|exact Q|exact H].
Qed.
Theorem above_at b i (A:derives G (Le b (rad v))) (N:derives G (raw (dst F) Natural [a;Succ i])) (P:derives G (raw (dst F) Natural [b;i])) (B:derives G (Le k i)) (I:derives G (Le (Succ i) n)) (L:derives G (raw (dst F) Lookup [D;i;srt c])):
 derives G (typed (dst F) n D z (srt c)).
Proof.
 eapply finish;[exact M|exact (variable _ _ _ _ _ _ _ _ M N0 D0 A C0 W P L I)|apply eq_reflexivity|exact (ArithmeticSubstitutionVariableValues.above_value _ _ _ _ _ _ _ _ _ original N P B out)|exact Q|exact H].
Qed.
Theorem above i (I0:derives G (Le i (width v))) (N:derives G (raw (dst F) Natural [a;Succ i])) (B:derives G (Le k i)) (I:derives G (Le (Succ i) n)) (L:derives G (raw (dst F) Lookup [D;i;srt c])):
 derives G (typed (dst F) n D z (srt c)).
Proof.
 eapply (ArithmeticOffsetOutputObserver.observe G F v);[exact M|];intros J f ta en m mf.
 rewrite ArithmeticProjectedBinderWeakening.typed_ren,ArithmeticArgumentPruning.unary_rename.
 pose proof (m _ M) as mm;rewrite ArithmeticProjectedBinderBudget.allocation_ren in mm;pose proof (ArithmeticOffsetOutputObserver.space _ _ _ mm) as wide.
 pose proof (m _ I0) as ib;cbn [rename_formula] in ib;unfold width in ib;rewrite iterate_rename in ib.
 assert (room:derives J (Le (iterate 128 (width (rn f v)))(out_bound (ren f F)))) by (eapply transitive;[unfold width;rewrite <-(iterate_add 128 347);apply (height_monotone 475 942);lia|eapply and_left;exact wide]).
 pose proof (m _ out) as yy;rewrite fact_rename in yy;cbn [map] in yy;rewrite ArithmeticArgumentPruning.unary_rename in yy.
 pose proof (m _ N) as nv;rewrite fact_rename in nv.
 pose proof (m _ W) as ww;unfold wf,ArithmeticNormalizedFacts.fact in ww;rewrite fact_rename in ww.
 pose proof (m _ L) as lk;rewrite fact_rename in lk;cbn [map] in lk;rewrite ArithmeticArgumentPruning.unary_rename in lk.
 pose proof (m _ C0) as cc;cbn [rename_formula] in cc;rewrite iterate_rename,ArithmeticArgumentPruning.unary_rename in cc.
 pose proof (m _ N0) as nn;pose proof (m _ D0) as dd;cbn [rename_formula] in nn,dd;rewrite iterate_rename in nn,dd.
 pose proof (m _ H) as path;rewrite ArithmeticLambdaWorkerProfile.prefix_rename in path;pose proof (m _ Q) as qq;rewrite ArithmeticParallelPassObservation.frame_rename in qq.
 pose (F0:=ren f F);pose (Q0:=ArithmeticParallelPassObservation.ren f q).
 change (derives J (typed (dst F0)(rn f n)(rn f D)(rn f z)(srt (rn f c)))).
 eapply (ArithmeticVariableEndpointTyping.select J (full F0 ta en) (rn f i)(width (rn f v)));[exact mf|exact ib|exact room|].
 intros K g b mv0 pb bb;rewrite ArithmeticProjectedBinderWeakening.typed_ren,ArithmeticArgumentPruning.unary_rename.
 pose proof (mv0 _ mm) as ma;rewrite ArithmeticProjectedBinderBudget.allocation_ren in ma.
 pose proof (mv0 _ nv) as na;rewrite fact_rename in na.
 pose proof (mv0 _ yy) as ya;rewrite fact_rename in ya;cbn [map] in ya;rewrite ArithmeticArgumentPruning.unary_rename in ya.
 pose proof (mv0 _ lk) as la;rewrite fact_rename in la;cbn [map] in la;rewrite ArithmeticArgumentPruning.unary_rename in la.
 pose proof (mv0 _ cc) as cb;cbn [rename_formula] in cb;rewrite iterate_rename,ArithmeticArgumentPruning.unary_rename in cb.
 pose proof (mv0 _ nn) as nb;pose proof (mv0 _ dd) as db;cbn [rename_formula] in nb,db;rewrite iterate_rename in nb,db.
 pose proof (mv0 _ ww) as wa;rewrite fact_rename in wa.
 unfold width in bb;rewrite !iterate_rename,<-(iterate_add 128 347) in bb.
 pose (F1:=ren g F0);pose (Q1:=ArithmeticParallelPassObservation.ren g Q0).
 pose proof (variable K F1 (rn g (rn f v)) (rn g (rn f n))(rn g (rn f D)) b (rn g (rn f i))(rn g (rn f c)) ma nb db bb cb wa pb la (mv0 _ (m _ I))) as atb.
 pose proof (ArithmeticSubstitutionVariableValues.above_value _ _ _ (rn g (rn f k))(rn g (rn f x))(rn g (rn f a))(rn g (rn f i)) b (rn g (rn f y)) (ArithmeticTypingOffsetModels.target_original _ _ (and_left _ _ _ ma)) na pb (mv0 _ (m _ B)) ya) as ez.
 eapply (finish K F1 (rn g (rn f v))(rn g (rn f n))(rn g (rn f D))(var b)(srt(rn g(rn f c)))(rn g(rn f c))(rn g(rn f y))(rn g(rn f z)) Q1 (rn g(rn f r)) ma atb (eq_reflexivity _ _) ez);[mv mv0 qq ArithmeticParallelPassObservation.frame_rename|mv mv0 path ArithmeticLambdaWorkerProfile.prefix_rename].
Qed.
End Cut.
End InOutput.
Section Cut.
Variables (G:list formula) (F:ArithmeticTypingOffsetParameters.parameters) (v n D a c k x y z r R:term) (q:nat->term).
Hypotheses (M:derives G (alloc F v)) (O:derives G (model (wb v) R (Succ(wb v))))
 (Y:derives G (fact R (Succ(wb v)) Substitute [k;x;var a;y])) (Q:derives G (fr q)) (H:derives G (pre (q 0)(q 5) n y z r)).
Local Definition observed:=lift_raw _ _ _ _ _ _ M O Y.
Definition selected:=InOutput.selected G F v n D a c k x y z r q M observed Q H.
Definition below:=InOutput.below G F v n D a c k x y z r q M observed Q H.
Definition above_at:=InOutput.above_at G F v n D a c k x y z r q M observed Q H.
Definition above:=InOutput.above G F v n D a c k x y z r q M observed Q H.
End Cut.
End ArithmeticProjectedSortedVariables.
Print Assumptions ArithmeticProjectedSortedVariables.selected.
Print Assumptions ArithmeticProjectedSortedVariables.below.
Print Assumptions ArithmeticProjectedSortedVariables.above.
