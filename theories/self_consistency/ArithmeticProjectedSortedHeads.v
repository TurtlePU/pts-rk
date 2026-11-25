(** Sorted products can be reassembled, and sorted universes retain their
    classifier, in the actual reusable offset output at any binder cutoff. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedModelSyntax ArithmeticTypingOffsetParameters ArithmeticProjectedBinderWeakening ArithmeticProjectedBinderBudget ArithmeticProjectedBinderOffsets
 ArithmeticOffsetOutputObserver ArithmeticProductEndpointTyping ArithmeticSelectedCodomainLeaves ArithmeticSortEndpointTyping ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation ArithmeticLambdaWorkerProfile
 ArithmeticParallelNormalEndpoint ArithmeticOperationLeaves ArithmeticTypingLeafValues ArithmeticTypedSourceLeafPackets.
Module ArithmeticProjectedSortedHeads.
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
Definition funding G F v (M:derives G (alloc F v)):derives G (And (Le (iterate 256 (width v))(out_bound F))(Le (iterate 256 (width v))(out_aux_bound F))).
Proof.
 pose proof (ArithmeticOffsetOutputObserver.space _ _ _ M) as X.
 assert (L:derives G (Le (iterate 256 (width v))(iterate 942 v))).
 { exact (height_monotone 603 942 ltac:(lia) G v). }
 apply and_intro;eapply transitive;[exact L|eapply and_left;exact X|exact L|eapply and_right;exact X].
Qed.
Definition product G F v n D A B a av b bv c cv (M:derives G (alloc F v))
 (N:derives G (Le n (width v))) (E:derives G (Le D (width v))) (K:derives G (Le (pi A B)(width v))) (C:derives G (Le c (width v)))
 (TA:derives G (typed (dst F) n D A (srt a))) (TB:derives G (typed (dst F) (Succ n)(extend D A) B (srt b)))
 (NA:derives G (raw (dst F) Natural [a;av])) (NB:derives G (raw (dst F) Natural [b;bv])) (NC:derives G (raw (dst F) Natural [c;cv]))
 (MX:derives G (raw (dst F) Maximum [Succ av;bv;cv])):derives G (typed (dst F) n D (pi A B)(srt c)).
Proof.
 eapply (ArithmeticOffsetOutputObserver.observe G F v);[exact M|];intros J f T H m mf.
 rewrite ArithmeticProjectedBinderWeakening.typed_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
 pose proof (m _ M) as mm;rewrite ArithmeticProjectedBinderBudget.allocation_ren in mm;pose proof (funding _ _ _ mm) as room.
 pose proof (m _ TA) as ta;rewrite ArithmeticProjectedBinderWeakening.typed_ren,ArithmeticArgumentPruning.unary_rename in ta.
 pose proof (m _ TB) as tb;rewrite ArithmeticProjectedBinderWeakening.typed_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in tb.
 pose proof (m _ N) as nn;pose proof (m _ E) as dd;pose proof (m _ C) as cc;pose proof (m _ K) as kk.
 unfold width in nn,dd,cc,kk;cbn [rename_formula] in nn,dd,cc,kk;rewrite iterate_rename in nn,dd,cc,kk;rewrite ArithmeticBinaryConstructors.binary_rename in kk.
 eapply (ArithmeticProductEndpointTyping.product J (full (ren f F) T H)(width (rn f v)) (rn f n)(rn f D)(rn f A)(rn f B)(rn f a)(rn f av)(rn f b)(rn f bv)(rn f c)(rn f cv));
 [exact mf|eapply and_left;exact room|eapply and_right;exact room|exact nn|exact dd|exact kk|exact cc|exact ta|exact tb| | | |];
 first [let h:=fresh in pose proof (m _ NA) as h;rewrite fact_rename in h;exact h|let h:=fresh in pose proof (m _ NB) as h;rewrite fact_rename in h;exact h|let h:=fresh in pose proof (m _ NC) as h;rewrite fact_rename in h;exact h|let h:=fresh in pose proof (m _ MX) as h;rewrite fact_rename in h;exact h].
Qed.
Definition fixed G P q n y z r v (M:derives G (conditions P)) (F:derives G (fr q)) (N:derives G (nf P n v)) (E:derives G (Eq y v)) (H:derives G (pre (q 0)(q 5) n y z r)):derives G (Eq z v).
Proof.
 eapply transitivity;[eapply (ArithmeticParallelNormalEndpoint.from_normal _ P q);[exact M|exact F| |exact H]|exact E].
 eapply ArithmeticFactTransport.transport;[|exact N];split;[apply eq_reflexivity|split;[apply symmetry;exact E|exact tt]].
Qed.
Theorem universe G F v P n D ns Ds a c k x y z q r R W (A:derives G (alloc F v)) (MP:derives G (conditions P))
 (N:derives G (Le n (width v))) (D0:derives G (Le D (width v))) (U:derives G (Le a (width v)))
 (WF:derives G (wf (dst F) n D)) (T:derives G (ty P ns Ds (srt a)(srt c)))
 (O:derives G (model W R (Succ W))) (Y:derives G (fact R (Succ W) Substitute [k;x;srt a;y]))
 (Q:derives G (fr q)) (H:derives G (pre (q 0)(q 5) n y z r)):derives G (And (Eq z (srt a))(typed (dst F) n D z (srt c))).
Proof.
 pose proof (ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ O Y) as ey.
 pose proof (ArithmeticTypingLeafValues.sort_value _ _ _ _ _ _ _ _ _ _ (normal_model _ _ MP) T) as classifier.
 eapply (ArithmeticOffsetOutputObserver.observe G F v);[exact A|];intros J f ta en m mf.
 pose (K:=full (ren f F) ta en).
 pose proof (m _ A) as aa;rewrite ArithmeticProjectedBinderBudget.allocation_ren in aa;pose proof (funding _ _ _ aa) as budget.
 pose proof (m _ MP) as mm;rewrite conditions_rename in mm.
 pose proof (m _ N) as nn;pose proof (m _ D0) as dd;pose proof (m _ U) as uu;unfold width in nn,dd,uu;cbn [rename_formula] in nn,dd,uu;rewrite iterate_rename in nn,dd,uu.
 pose proof (ArithmeticSortEndpointTyping.funding J K (srcRen f P) (width (rn f v))(rn f n)(rn f D)(rn f a) mf mm (and_left _ _ _ budget)(and_right _ _ _ budget) nn dd uu) as room.
 pose proof (m _ WF) as ww;unfold wf,ArithmeticNormalizedFacts.fact in ww;rewrite fact_rename in ww.
 pose proof (m _ T) as tt;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticArgumentPruning.unary_rename in tt.
 pose proof (ArithmeticSortEndpointTyping.any_context _ K (srcRen f P)(rn f n)(rn f D)(rn f ns)(rn f Ds)(rn f a)(srt (rn f c)) room ww tt) as val.
 pose proof (m _ H) as path;rewrite ArithmeticLambdaWorkerProfile.prefix_rename in path.
 pose proof (m _ Q) as qq;rewrite ArithmeticParallelPassObservation.frame_rename in qq.
 pose proof (m _ ey) as e0;cbn [rename_formula] in e0;rewrite ArithmeticArgumentPruning.unary_rename in e0.
 pose proof (fixed _ K (ArithmeticParallelPassObservation.ren f q)(rn f n)(rn f y)(rn f z)(rn f r)(srt (rn f a)) mf qq (and_right _ _ _ val) e0 path) as same.
 pose proof (m _ classifier) as clas;cbn [rename_formula] in clas;rewrite !ArithmeticArgumentPruning.unary_rename in clas.
 pose proof (symmetry _ _ _ same) as other.
 cbn [rename_formula];rewrite ArithmeticProjectedBinderWeakening.typed_ren,!ArithmeticArgumentPruning.unary_rename.
 apply and_intro;[exact same|apply and_intro;eapply ArithmeticFactTransport.transport;[|eapply and_left;exact val| |eapply and_right;exact val];fields].
Qed.
End ArithmeticProjectedSortedHeads.
Print Assumptions ArithmeticProjectedSortedHeads.product.
Print Assumptions ArithmeticProjectedSortedHeads.universe.
