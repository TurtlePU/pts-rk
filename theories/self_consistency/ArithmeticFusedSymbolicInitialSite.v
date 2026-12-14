(** The selected-head comparison at the literal initial contraction. The
    bounded source window chooses the original application, both child
    stamps, and the complete substitution/copy used at the swept site. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticTypedOffsetPrefix ArithmeticTypingOffsetParameters
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead ArithmeticSelectedStampPrefixSupply ArithmeticLambdaCallOrigin
 ArithmeticOriginalLambdaArgument ArithmeticFreshProductGrades ArithmeticInitialApplicationCopy ArithmeticFirstMarkedApplication ArithmeticOccurrenceCopyCarrier
 ArithmeticOccurrenceCopyDescent ArithmeticFusedSymbolicOriginalCoordinates ArithmeticFusedSymbolicSelectedSite ArithmeticTypedContractumStamps ArithmeticTypedUniformContractum
 ArithmeticRankedRedexProgram ArithmeticUniformSweepProvenance ArithmeticUniformSweepSite ArithmeticUniformSweepBetaSource ArithmeticLiftedPassInvariant
 ArithmeticRankedOccurrenceInduction ArithmeticOffsetSubstitutionSetup ArithmeticSourceModelWitnesses ArithmeticOriginalApplicationOccurrences
 ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSymbolicInitialSite.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation var:=(unary TVar). Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation env:=(binary GExtend).
Local Abbreviation prefix:=ArithmeticTypedOffsetPrefix.state. Local Abbreviation pack:=ArithmeticOriginalLambdaArgument.args.
Local Abbreviation orig:=ArithmeticLambdaCallOrigin.origin. Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation op:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation first:=ArithmeticInitialApplicationCopy.first. Local Abbreviation obs_site:=ArithmeticUniformSweepSite.site.
Local Abbreviation deco:=ArithmeticLiftedPassInvariant.decorate. Local Abbreviation beta:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation observed:=ArithmeticUniformSweepProvenance.call. Local Abbreviation align:=ArithmeticUniformSweepBetaSource.align.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let V:=constr:(and_right _ _ _ H) in get V].
Definition context G O n D E E' (eq:derives G (Eq E E'))(H:derives G (prefix O n D Zero E)):derives G (prefix O n D Zero E').
Proof.
 pose (m:=eq_subst G E E' (prefix (ArithmeticTypingOffsetParameters.rename_parameters S O)(shift_term n)(shift_term D) Zero (Var 0))).
 unfold inst in m;rewrite !ArithmeticTypedOffsetPrefix.state_subst,!ArithmeticTypingOffsetParameters.parameters_inst,!instantiate_shift_term in m;exact (m eq H).
Qed.
Definition change G X n D y y' g l h (eq:derives G (Eq y y'))(H:derives G (payload X n D y g l h)):derives G (payload X n D y' g l h).
Proof.
 pose (m:=eq_subst G y y' (payload (ren S X)(shift_term n)(shift_term D)(Var 0)(shift_term g)(shift_term l)(shift_term h))).
 unfold inst in m;rewrite !payload_sub,!sub_shift,!instantiate_shift_term in m;exact (m eq H).
Qed.
Section Original.
Context (G:list formula)(X:settings)(w:fs)(c t A body C ca i cb j U V l h z flag:term).
Let a:=pack (w 0)(w 1) A C (w 3)(w 4) ca i cb j.
Let tag:=bind (w 4) i l z.
Context (M:derives G (ready X))(origin:derives G (orig X a body U V l h z flag))
 (arg:derives G (Eq (w 5)(lam A body)))(classifier:derives G (Eq (w 2)(pi A C))).
Definition at_first pp r0 cut tab image hf p q s r d old motive P
 (I:derives G (first X pp w (var c) t r0 tag (Succ Zero) cut tab image hf))
 (Y:derives G (Eq (w 10)(app (s 2)(s 3))))(L:derives G (Eq image (stamp (s 10)(s 4)(s 5))))
 (site:obs_site G (deco motive) p q d (op old) s (r 9))(edges:derives G (observed (deco motive) p d old s r))(frame:beta G p old s d r P):derives G (align s r).
Proof.
 pose (cb0:=ArithmeticOccurrenceCopyCarrier.fields (w 12)(w 13) cut tab).
 pose (original:=and_left _ _ _ I);pose (matrix:=and_left _ _ _ original).
 pose (src:=and_left _ _ _ (and_right _ _ _ original)).
 pose (action:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ I))).
 assert (start:derives G (move cb0 Zero (lam A body) tag (app (var c) t)(stamp (r0 5)(r0 10)(r0 12))(app (s 2)(s 3))(stamp (s 10)(s 4)(s 5)))).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact action]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact action]];
   repeat first [split|exact tt|apply eq_reflexivity|exact arg|exact src|exact Y|exact L]. }
 pose (srcctx:=ArithmeticFreshProductGrades.ctx a).
 assert (past:derives G (prefix (prefixes X)(Succ(w 0)) srcctx Zero (env (w 1)(w 2)))).
 { eapply (context G (prefixes X)(Succ(w 0)) srcctx srcctx);[apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|apply symmetry;exact classifier]|do 3 eapply and_right;eapply and_left;exact origin]. }
 pose (application:=ArithmeticFusedSymbolicOriginalCoordinates.depth G X (Succ(w 0))(Add (Succ(w 0)) Zero)(env (w 1)(w 2))(var c) t (w 7) r0 (symmetry _ _ _ (arithmetic _ _ (addition_zero _))) matrix).
 eapply (ArithmeticFusedSymbolicSelectedSite.direct G X a p q s r cb0 r0 Zero (env(w 1)(w 2)) c t (w 7) body U V l h z flag d old motive P);
 [exact M|eapply and_left;eapply and_right;exact I|exact origin|exact past|exact application|exact site|exact edges|exact frame|exact start].
Qed.
Definition at_window pp S1 goal (setup:derives G (ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X)(obs X)))
 (space:derives G (ArithmeticSelectedStampPrefixSupply.space (prefixes X)(obs X)))
 (input:derives G (ArithmeticTypedContractumStamps.window (obs X) w))(room:derives G (ArithmeticTypedUniformContractum.target (obs X) pp w))
 (head:derives G (Eq (w 6)(app (var c) t)))
 (go:ArithmeticFirstMarkedApplication.continuation G X pp w (var c) t tag (Succ Zero) goal):derives G goal.
Proof.
 eapply ArithmeticFirstMarkedApplication.with_argument;[exact M|exact setup|exact space|exact input|exact room|exact head| |exact go].
 eapply (change G X (w 0)(w 1)(lam A body)(w 5)(w 4) tag (Succ Zero));[apply symmetry;exact arg|eapply and_left;eapply and_right;exact origin].
Qed.
End Original.
End ArithmeticFusedSymbolicInitialSite.
Print Assumptions ArithmeticFusedSymbolicInitialSite.at_first.
Print Assumptions ArithmeticFusedSymbolicInitialSite.at_window.
