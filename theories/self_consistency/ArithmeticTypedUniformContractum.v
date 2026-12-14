(** Initial fixed-history decoration from the original normal, typed beta
    operands and their actual raw substitution. The stored label represents
    every inherited declaration of the original context. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticSelectedStampWitness ArithmeticSelectedStampStorage ArithmeticSelectedStampLeaves ArithmeticSelectedStampJoins ArithmeticSelectedStampSupply ArithmeticSelectedStampSynthesis ArithmeticSelectedDeclarationHead ArithmeticSelectedStampPrefixSupply ArithmeticTypingShiftSetup ArithmeticTypingOffsetParameters ArithmeticRankStampWitness ArithmeticRankedLabelCeiling ArithmeticRankedLabelInitialization ArithmeticRankedSubstitutionSupply ArithmeticTypedContractumStamps ArithmeticTypedGuardedContractum ArithmeticTypedContractumDeclarations ArithmeticStampCopyGuardedSource ArithmeticGuardedContractumCeiling ArithmeticUniformStampObservers ArithmeticUniformStampSupply ArithmeticUniformStampBounds ArithmeticUniformContractumRows ArithmeticUniformContractumSupply ArithmeticTypedUniformStampStore ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticTypedUniformContractum.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticTypedContractumStamps.ArithmeticTypedContractumStamps.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation lift_slots:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation carrier:=ArithmeticRankStampWitness.carrier.
Local Abbreviation width:=ArithmeticRankStampWitness.width.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation inputs:=ArithmeticSelectedDeclarationHead.inputs.
Local Abbreviation space:=ArithmeticSelectedStampPrefixSupply.space.
Local Abbreviation obs0:=ArithmeticTypedGuardedContractum.observers.
Local Abbreviation init:=ArithmeticRankedLabelInitialization.cap.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition target P (p s:fs):=And (ArithmeticUniformStampObservers.models p) (And (Le (carrier P) (p 0)) (And (Le (s 11) (p 2)) (scope (p 1) (p 3) s))).
Definition stored (p s:fs) X:=ArithmeticTypedUniformStampStore.stored p (prefixes X) (width (obs X)) (s 11) (s 0) (s 1) (s 10) (s 9).
Lemma target_ren P p s f:rename_formula f (target P p s)=target (rename_parameters f P) (lift_slots f p) (lift_slots f s).
Proof. unfold target;cbn [rename_formula];rewrite ArithmeticUniformStampObservers.models_ren,scope_ren;reflexivity. Qed.
Lemma stored_ren p s X f:rename_formula f (stored p s X)=stored (lift_slots f p) (lift_slots f s) (ren f X).
Proof. unfold stored;rewrite ArithmeticTypedUniformStampStore.stored_ren;reflexivity. Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let q:=fresh in pose proof (and_right _ _ _ H) as q;get q].
Definition selected G X S1 p s l h b d T Z (M:derives G (ready X)) (I:derives G (inputs S1 (prefixes X) (obs X))) (P:derives G (space (prefixes X) (obs X)))
 (D:derives G (window (obs X) s)) (W:derives G (target (obs X) p s)) (MC:derives G (ArithmeticRankedLabelCeiling.model (init (p 0)) T))
 (LX:derives G (payload X (s 0) (s 1) (s 5) (s 4) l h)) (LT:derives G (payload X (Succ (s 0)) (binary GExtend (s 1) (s 2)) (s 6) (s 9) b d))
 (go:ArithmeticUniformContractumSupply.result G p (slots X (p 1) (p 3) s l h b d) (obs0 X) Z):derives G Z.
Proof.
 pose (z:=slots X (p 1) (p 3) s l h b d);pose (o:=obs0 X).
 assert (sc:derives G (scope (p 1) (p 3) s)) by get W.
 pose proof (source G X S1 (p 1) (p 3) s l h b d M I P D sc LX LT) as ff.
 eapply (ArithmeticUniformContractumSupply.fresh G p z o (ArithmeticTypingOffsetParameters.substitutions (prefixes X)) (init(p 0)) T (init(p 0)) T _ ff).
 - apply and_intro;[exact (ArithmeticTypedGuardedContractum.guarded _ X _ _ _ _ _ _ M LT)|exact (ArithmeticTypedGuardedContractum.guarded _ X _ _ _ _ _ _ M LX)].
 - apply and_intro;[exact MC|apply and_intro;[|apply and_intro;[exact MC|]]].
   + eapply ArithmeticRankedLabelInitialization.initialize;[exact (ArithmeticRankedSubstitutionSupply.body_model _ _ _ ff)|exact (ArithmeticRankedSubstitutionSupply.body_stamp _ _ _ ff)|exact MC|get W|apply reflexive].
   + eapply ArithmeticRankedLabelInitialization.initialize;[exact (ArithmeticRankedSubstitutionSupply.arg_model _ _ _ ff)|exact (ArithmeticRankedSubstitutionSupply.arg_stamp _ _ _ ff)|exact MC|get W|apply reflexive].
 - apply and_intro;[get W|apply and_intro;[get W|apply and_intro;[apply eq_reflexivity|apply and_intro;[eapply transitive;[get W|apply ArithmeticUniformStampBounds.grade_room]|eapply and_right;exact sc]]]].
 - exact go.
Qed.
Definition labelled G X S1 p s l h b d T (M:derives G (ready X)) (I:derives G (inputs S1 (prefixes X) (obs X))) (P:derives G (space (prefixes X) (obs X)))
 (D:derives G (window (obs X) s)) (W:derives G (target (obs X) p s)) (MC:derives G (ArithmeticRankedLabelCeiling.model (init (p 0)) T))
 (LX:derives G (payload X (s 0) (s 1) (s 5) (s 4) l h)) (LT:derives G (payload X (Succ (s 0)) (binary GExtend (s 1) (s 2)) (s 6) (s 9) b d)):
 derives G (stored p s X).
Proof.
 eapply (selected G X S1 p s l h b d T _ M I P D W MC LX LT).
 intros K f C a v mv cert fixed;rewrite stored_ren.
   pose proof (mv _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm;pose proof (mv _ D) as dd;rewrite window_ren in dd;pose proof (mv _ LX) as xx;rewrite payload_ren in xx;pose proof (mv _ LT) as tt;rewrite payload_ren,ArithmeticBinaryConstructors.binary_rename in tt.
   eapply (ArithmeticTypedUniformStampStore.pack K (lift_slots f p) (prefixes (ren f X)) (width (obs (ren f X))) (rn f (s 11)) (rn f (s 0)) (rn f (s 1)) (rn f (s 10)) (rn f (s 9)) a v).
   + eapply and_left;exact fixed.
   + eapply (ArithmeticTypedContractumDeclarations.collect K (ren f X) (rn f (p 1)) (rn f (p 3)) (lift_slots f s) (rn f l) (rn f h) (rn f b) (rn f d));[exact mm|exact dd|exact xx|exact tt|].
     eapply and_right;exact fixed.
Qed.
Definition from_labels G X S1 p s l h b d (M:derives G (ready X)) (I:derives G (inputs S1 (prefixes X) (obs X))) (P:derives G (space (prefixes X) (obs X)))
 (D:derives G (window (obs X) s)) (W:derives G (target (obs X) p s)) (LX:derives G (payload X (s 0) (s 1) (s 5) (s 4) l h)) (LT:derives G (payload X (Succ (s 0)) (binary GExtend (s 1) (s 2)) (s 6) (s 9) b d)):
 derives G (stored p s X).
Proof.
 eapply (ArithmeticUniformStampSupply.ceiling G (init(p 0)));intros K f T mv mc;rewrite stored_ren.
 pose proof (mv _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm;pose proof (mv _ I) as ii;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in ii;pose proof (mv _ P) as pp;rewrite ArithmeticSelectedStampPrefixSupply.space_ren in pp.
 pose proof (mv _ D) as dd;rewrite window_ren in dd;pose proof (mv _ W) as ww;rewrite target_ren in ww;pose proof (mv _ LX) as xx;rewrite payload_ren in xx;pose proof (mv _ LT) as tt;rewrite payload_ren,ArithmeticBinaryConstructors.binary_rename in tt.
 eapply (labelled K (ren f X) (ArithmeticTypingShiftSetup.rename_parameters f S1) (lift_slots f p) (lift_slots f s) (rn f l) (rn f h) (rn f b) (rn f d) T mm ii pp dd ww mc xx tt).
Qed.
Theorem from_typing G X S1 p s (M:derives G (ready X)) (I:derives G (inputs S1 (prefixes X) (obs X))) (P:derives G (space (prefixes X) (obs X)))
 (D:derives G (window (obs X) s)) (W:derives G (target (obs X) p s)):derives G (stored p s X).
Proof.
 eapply (ArithmeticSelectedStampJoins.pair G X (s 0) (s 1) (s 5) (s 4) (Succ(s 0)) (binary GExtend (s 1) (s 2)) (s 6) (s 9)).
 - eapply (ArithmeticSelectedStampSynthesis.synthesize _ X S1 _ _ _ (s 2) (s 3));[exact M|exact I|get D|get D|get D].
 - eapply (classified _ X S1 _ _ _ (s 7) (s 8));[exact M|exact I|get D|get D|get D].
 - intros K f mv l h b d lx lt;rewrite stored_ren;rewrite ArithmeticBinaryConstructors.binary_rename in lt.
   pose proof (mv _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm;pose proof (mv _ I) as ii;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in ii;pose proof (mv _ P) as pp;rewrite ArithmeticSelectedStampPrefixSupply.space_ren in pp.
   pose proof (mv _ D) as dd;rewrite window_ren in dd;pose proof (mv _ W) as ww;rewrite target_ren in ww.
   exact (from_labels K (ren f X) (ArithmeticTypingShiftSetup.rename_parameters f S1) (lift_slots f p) (lift_slots f s) l h b d mm ii pp dd ww lx lt).
Qed.
Theorem initialize G P p s X (M:derives G (conditions P)) (D:derives G (window P s)) (W:derives G (target P p s))
 (go:forall J f S1 F Z Q H,ext G J f->let Y:=Settings (rename_parameters f P) F Z Q H in derives J (ready Y)->derives J (inputs S1 F (obs Y))->derives J (space F (obs Y))->derives J (stored (lift_slots f p) (lift_slots f s) Y)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticSelectedStampSupply.supply G P);[exact M|];intros J f S1 F Z Q H mv;cbv zeta;intros rd input sp tab.
 eapply (go J f S1 F Z Q H mv rd input sp);eapply (from_typing J _ S1);[exact rd|exact input|exact sp|pose proof (mv _ D) as d;rewrite window_ren in d;exact d|pose proof (mv _ W) as w;rewrite target_ren in w;exact w].
Qed.
End ArithmeticTypedUniformContractum.
Print Assumptions ArithmeticTypedUniformContractum.initialize.
