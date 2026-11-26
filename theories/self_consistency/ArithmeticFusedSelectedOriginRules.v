(** Preserve the indexed original declarations through each physical
    construction. Copying a generated redex uses the actual post-pass
    stamp and transfers all selectors together. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticRankedSubstitutionNodeData ArithmeticRankStampShiftFrame ArithmeticUniformStampObservers ArithmeticUniformSweepWitness ArithmeticUniformSweepSite
 ArithmeticUniformSweepStep ArithmeticUniformSweepStructural ArithmeticUniformSweepNodeFrame ArithmeticUniformSweepChildren ArithmeticUniformSweepProvenance
 ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformContractumSupply ArithmeticParallelPassViewSyntax
 ArithmeticFusedSelectedLexicalRules ArithmeticFusedSelectedOrigins ArithmeticFusedSelectedLexical ArithmeticSourceModelWitnesses
 ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedOriginRules.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation lexical:=ArithmeticFusedSelectedOrigins.motive.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation carries:=ArithmeticUniformSweepStep.carries. Local Abbreviation all:=ArithmeticFusedSelectedOrigins.all.
Local Abbreviation named:=ArithmeticFusedSelectedOrigins.named. Local Abbreviation site:=ArithmeticUniformSweepSite.site.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape. Local Abbreviation transition:=ArithmeticUniformSweepWitness.transition.
Local Abbreviation origin_of:=ArithmeticFusedSelectedOrigins.origin_out.
Definition child (right:bool) (n m:term):=if right then m else n.
Definition descend_one G (p:fs) b v s side (M:derives G (models p))
 (S:derives G (all p (s 1)(source (shape b v)s)(stamp (shape b v)s))):
 derives G (all p (child side (s 1)(next(node(shape b v))(s 1)))(child side (s 2)(s 3))(child side (s 4)(s 5))).
Proof.
 apply ArithmeticFusedSelectedOrigins.introduce;intros J f i g m bi bg H.
 pose proof (m _ S) as old;rewrite ArithmeticFusedSelectedOrigins.all_ren,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in old.
 pose proof (m _ M) as graphs;rewrite ArithmeticUniformStampObservers.models_ren in graphs.
 pose (sub:=ArithmeticFusedSelectedOrigins.use J (ren f p) _ _ _ i g old bi bg H).
 pose (both:=ArithmeticFusedSelectedLexicalRules.children J (named (ren f p)i g)b v (ren f s) graphs sub).
 destruct side;cbn [child];[rewrite next_rename;eapply and_right;exact both|eapply and_left;exact both].
Defined.
Definition descend G p q d b v s u (S:site G lexical p q d (shape b v)s u):
 derives G (ArithmeticUniformSweepChildren.origins lexical p (shape b v)s).
Proof.
 pose (k:=shape b v);pose (scope:=origin_of G p (s 1)(source k s)(stamp k s)(grade k s)(flag k)(ArithmeticUniformSweepSite.before S)).
 pose (M:=and_left _ _ _ (ArithmeticUniformSweepSite.supplied0 S)).
 apply and_intro;apply ArithmeticFusedSelectedOrigins.origin_in;[exact (descend_one G p b v s false M scope)|exact (descend_one G p b v s true M scope)].
Defined.
Definition transfer G p n t l u a (H:derives G (all p n t l))(N:derives G (Le n(rank p)))(U:derives G (carries p n t l u a)):derives G (all p n u a).
Proof.
 apply ArithmeticFusedSelectedOrigins.introduce;intros J f i g m bi bg input.
 pose proof (m _ H) as prior;rewrite ArithmeticFusedSelectedOrigins.all_ren in prior.
 pose proof (m _ U) as step;rewrite ArithmeticUniformSweepStep.carries_ren in step.
 pose proof (m _ N) as nroom;cbn [rename_formula] in nroom;rewrite ArithmeticUniformStampObservers.rank_ren in nroom.
 exact (ArithmeticFusedSelectedLexicalRules.transport J (named (ren f p)i g)(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)
 (ArithmeticFusedSelectedOrigins.use _ _ _ _ _ _ _ prior bi bg input) nroom bg step).
Defined.
Definition advance G p q d k s u t l h (S:site G lexical p q d k s u)(U:derives G (carries p (s 1)(source k s)(stamp k s)t l)):
 derives G (transition lexical p (s 1)(source k s)(stamp k s)(grade k s)(flag k)t l h).
Proof.
 apply and_intro;[apply ArithmeticFusedSelectedOrigins.origin_in|apply ArithmeticFusedSelectedOrigins.edge].
 exact (transfer _ _ _ _ _ _ _ (origin_of G p (s 1)(source k s)(stamp k s)(grade k s)(flag k)(ArithmeticUniformSweepSite.before S))
 (ArithmeticFusedSelectedLexicalRules.depth_room G lexical p q d k s u S) U).
Defined.
Theorem copy G p q d old s r P (S:site G lexical p q d (Application old) s (r 9))
 (F:ArithmeticUniformSweepBetaSource.frame G p old s d r P)(align:derives G (ArithmeticUniformSweepBetaSource.align s r)):
 derives G (ArithmeticUniformSweepSite.answer lexical p d (Application old)s (r 9)).
Proof.
 eapply (ArithmeticUniformSweepBeta.advance G p old s d r P _ F align);intros K f C l h m cp post;rewrite ArithmeticUniformSweepSite.answer_ren.
 eapply ArithmeticUniformSweepWitness.pack;[exact post|].
 pose (moved:=ArithmeticUniformSweepSite.lift _ _ _ _ _ _ _ _ K f m S).
 eapply (advance K _ _ _ (Application old)(ren f s)(rn f(r 9))(rn f(r 9)) l h moved);do 2 eapply and_right;exact post.
Qed.
End ArithmeticFusedSelectedOriginRules.
Print Assumptions ArithmeticFusedSelectedOriginRules.copy.
Print Assumptions ArithmeticFusedSelectedOriginRules.descend.
