(** The domain fields of a retained binder coincide by stamp inversion.
    Its old and new bodies have the same grade by descent to the actual
    child substitution, including the independently shifted operand. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftProgram ArithmeticOffsetShiftEnvelopes
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticRankedOccurrenceInduction ArithmeticUniformRankedNodes
 ArithmeticUniformStampObservers ArithmeticUniformSweepFamily ArithmeticUniformSweepBeta ArithmeticUniformSweepBetaSource ArithmeticSelectedStampProgram ArithmeticSelectedStampViews
 ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyBinderParts ArithmeticFusedOccurrenceCopyActiveSite ArithmeticFusedOccurrenceCopyOperand
 ArithmeticFusedOccurrenceCopyActiveGrades ArithmeticFusedOccurrenceCopyActivePrices ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyTreeLive
 ArithmeticFusedOccurrenceCopyNodes ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyActiveBinder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation fs:=(nat->term). Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation guard:=ArithmeticUniformStampObservers.guard_size.
Local Abbreviation ent:=ArithmeticRankedRedexCases.entry. Local Abbreviation raw:=ArithmeticCheckerFacts.fact. Local Abbreviation ready:=ArithmeticUniformSweepFamily.ready.
Local Abbreviation tag:=ArithmeticSelectedStampViews.btag. Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Definition sel(p:fs)n k t l g:=ArithmeticSelectedStampProgram.selected(p 9)(guard p)n k t l g.
Local Abbreviation limit:=ArithmeticOffsetShiftEnvelopes.limit. Local Abbreviation extras:=ArithmeticFusedOccurrenceCopyOperand.extras. Local Abbreviation settings:=ArithmeticFusedOccurrenceCopyActiveSite.settings.
Local Abbreviation action:=ArithmeticFusedOccurrenceCopyOperand.action. Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation rg:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation backward:=ArithmeticFusedOccurrenceCopyNodes.backward. Local Abbreviation answers:=ArithmeticFusedOccurrenceCopyMotive.answers.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Lemma offset_ren p cb P n0 x lab price k n y l g f:
 rename_formula f(action(settings 6 p cb(extras P n0 x lab price))k n y l g Zero)=
 action(settings 6(ren f p)(ren f cb)(extras(rg f P)(rn f n0)(rn f x)(rn f lab)(rn f price)))(rn f k)(rn f n)(rn f y)(rn f l)(rn f g)Zero.
Proof. unfold action;cbn [rename_formula rename_term];rewrite ArithmeticOffsetShiftProgram.fact_rename;reflexivity. Qed.
Definition witnessed G p v s r P cb d k n y l g z
 (F:frame G p v s d r P)(M:derives G(cm cb))(room:derives G(Le(Succ n)(rank p)))
 (on:derives G(action(settings 6 p cb(extras P(s 1)(r 6)(r 7)(s 7)))k n y l g Zero))(shifted:derives G(raw(cb 1)(Succ(cb 0))Shift[Zero;y;z])):
 derives G(action(settings 6 p cb(extras P(s 1)(r 6)(r 7)(s 7)))(Succ k)(Succ n)z l g Zero).
Proof.
 pose (w:=ArithmeticUniformSweepBetaSource.family _ _ _ _ _ _ _ F).
 eapply ArithmeticFusedOccurrenceCopyOperand.next;[exact w|eapply ArithmeticUniformSweepFamily.argument;[exact w|eapply ArithmeticUniformSweepBetaSource.observers;exact F|eapply ArithmeticUniformSweepBetaSource.arg_scope;exact F]|get M|exact room|exact on|exact shifted].
Defined.
Theorem prices G p v s r P cb d n k y l g bit A t cv dom al bl B z CV DOM cl zl c bg bh e BG BH
 (F:frame G p v s d r P)(M:derives G(cm cb))(on:derives G(action(settings 6 p cb(extras P(s 1)(r 6)(r 7)(s 7)))k n y l g Zero))
 (old:derives G(ent(pars p)c(Succ(Succ n))t bl bg bh))(new:derives G(ent(pars p)e(Succ n)z zl BG BH))
 (H:derives G(sel p(Succ n)k(binary(tag bit)A t)(bind cv dom al bl)g))
 (C:derives G(moves cb k y l(binary(tag bit)A t)(bind cv dom al bl)(binary(tag bit)B z)(bind CV DOM cl zl))):
 derives G(And(Eq dom DOM)(Eq bg BG)).
Proof.
 pose (mm:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F).
 pose (lex:=ArithmeticSelectedStampViews.binder G(guard p)(p 9)(limit(p 1))(p 6)(Succ n)k A t al bl cv dom g bit ltac:(get mm)H).
 pose (labels:=ArithmeticFusedOccurrenceCopyBinderParts.stamps G cb k l A t al bl cv dom bit CV DOM cl zl M(and_right _ _ _ C)).
 apply and_intro;[get labels|].
 eapply (ArithmeticFusedOccurrenceCopyBinderParts.children G cb k y l A t al bl cv dom bit B z CV DOM cl zl _ M C);intros K f raised mv images.
 pose (ff:=ArithmeticUniformSweepBeta.lift G p v s d r P K f mv F);pose proof(mv _ M) as mc;rewrite ArithmeticOccurrenceCopyDescent.models_ren in mc.
 pose proof(mv _ on) as comp;rewrite offset_ren in comp;pose proof(mv _ (and_right _ _ _ lex)) as choose.
 rewrite ArithmeticSelectedStampProgram.selected_rename,ArithmeticUniformStampObservers.guard_ren in choose.
 pose proof(mv _ old) as old0;pose proof(mv _ new) as new0;unfold ent in old0,new0;rewrite ArithmeticRankedRedexProgram.fact_rename in old0,new0.
 pose(pf:=ren f p);pose(sf:=ren f s);pose(rf:=ren f r);pose(Pf:=rg f P);pose(cbf:=ren f cb).
 assert (O:derives K(ent(pars pf)(rn f c)(Succ(Succ(rn f n)))(rn f t)(rn f bl)(rn f bg)(rn f bh))) by (unfold ent;cbn [pars];unfold pf;rewrite <-ArithmeticUniformStampObservers.rank_ren;exact old0).
 assert (N:derives K(ent(pars pf)(rn f e)(Succ(rn f n))(rn f z)(rn f zl)(rn f BG)(rn f BH))) by (unfold ent;cbn [pars];unfold pf;rewrite <-ArithmeticUniformStampObservers.rank_ren;exact new0).
 pose (room:=ArithmeticRankedCompactRows.field K(pars pf)(rn f e)(Succ(rn f n))(rn f z)(rn f zl)(rn f BG)(rn f BH)1 N).
 pose (op:=witnessed K pf v sf rf Pf cbf(rn f d)(rn f k)(rn f n)(rn f y)(rn f l)(rn f g)raised ff mc room comp (and_left _ _ _ images)).
 eapply (ArithmeticFusedOccurrenceCopyActiveGrades.child K pf v sf rf Pf cbf(rn f d)(Succ(rn f n))(Succ(rn f k))raised(rn f l)(rn f g)
 (rn f t)(rn f bl)(rn f z)(rn f zl)(rn f c)(rn f bg)(rn f bh)(rn f e)(rn f BG)(rn f BH));[exact ff|exact mc|exact room|exact op|exact O|exact N|exact choose|do 2 eapply and_right;exact images].
Qed.
Theorem lambda G Q p v s r P cb d n k y l g A t cv dom al bl B z CV DOM cl zl c bg bh e BG BH ag ah hf
 (F:frame G p v s d r P)(M:derives G(cm cb))(on:derives G(action(settings 6 p cb(extras P(s 1)(r 6)(r 7)(s 7)))k n y l g Zero))
 (source:derives G(good Q p(Succ n)(binary TLam A t)(bind cv dom al bl)))(old:derives G(ent(pars p)c(Succ(Succ n))t bl bg bh))
 (root:derives G(ent(pars p)e n(binary TLam B z)(bind CV DOM cl zl)CV hf))(ann:derives G(ent(pars p)e n B cl ag ah))(new:derives G(ent(pars p)e(Succ n)z zl BG BH))
 (H:derives G(sel p(Succ n)k(binary TLam A t)(bind cv dom al bl)g))(C:derives G(moves cb k y l(binary TLam A t)(bind cv dom al bl)(binary TLam B z)(bind CV DOM cl zl)))
 (pull:backward G Q p(Succ n)(binary TLam A t)(bind cv dom al bl)n(binary TLam B z)(bind CV DOM cl zl)):
 derives G(answers Q p n(binary TLam B z)(bind CV DOM cl zl)(binary TLam B z)(bind CV DOM cl zl)).
Proof.
 pose (E:=prices G p v s r P cb d n k y l g true A t cv dom al bl B z CV DOM cl zl c bg bh e BG BH F M on old new H C).
 eapply ArithmeticFusedOccurrenceCopyActivePrices.lambda_header;[pose (m:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F);get m|exact source|exact old|exact root|exact ann|exact new|get E|get E|exact pull].
Qed.
End ArithmeticFusedOccurrenceCopyActiveBinder.
Print Assumptions ArithmeticFusedOccurrenceCopyActiveBinder.prices.
Print Assumptions ArithmeticFusedOccurrenceCopyActiveBinder.lambda.
