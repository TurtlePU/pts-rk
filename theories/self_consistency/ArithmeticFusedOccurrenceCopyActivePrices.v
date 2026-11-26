(** The constructor headers in the active induction. The application
    recovers the fresh operand price by its literal guarded copy.
    Lambda queries can be read against concrete ranked body rows. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCallCongruence ArithmeticFactTransport ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction
 ArithmeticSelectedStampProgram ArithmeticSelectedStampViews ArithmeticOffsetShiftEnvelopes ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepBetaSource
 ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRouteAlternatives ArithmeticFusedOccurrenceCopySweepCode ArithmeticFusedOccurrenceCopySweepChain
 ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyPrices
 ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyNodes ArithmeticFusedOccurrenceCopyActiveSite
 ArithmeticFusedOccurrenceCopyOperand ArithmeticFusedOccurrenceCopyActiveGrades ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyActivePrices.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam).
Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation guard:=ArithmeticUniformStampObservers.guard_size. Local Abbreviation limit:=ArithmeticOffsetShiftEnvelopes.limit.
Local Definition sel(p:fs)n k t l g:=ArithmeticSelectedStampProgram.selected(p 9)(guard p)n k t l g.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation ent:=ArithmeticRankedRedexCases.entry.
Local Abbreviation model:=ArithmeticRankedRedexCases.model_at. Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation action:=ArithmeticFusedOccurrenceCopyOperand.action.
Local Abbreviation settings:=ArithmeticFusedOccurrenceCopyActiveSite.settings. Local Abbreviation extras:=ArithmeticFusedOccurrenceCopyOperand.extras.
Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation reading:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation side:=ArithmeticFusedOccurrenceCopySweepCode.side.
Local Abbreviation answers:=ArithmeticFusedOccurrenceCopyMotive.answers. Local Abbreviation backward:=ArithmeticFusedOccurrenceCopyNodes.backward.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Theorem application G Q p v s r P cb d n k y l g f x a b j fn z fl zl J c i h c' I h'
 (F:frame G p v s d r P)(M:derives G(cm cb))(room:derives G(Le n(rank p)))
 (on:derives G(action(settings 6 p cb(extras P(s 1)(r 6)(r 7)(s 7)))k n y l g Zero))
 (src:derives G(good Q p(Succ n)(app f x)(stamp j a b)))
 (T:derives G(ent(pars p)c(Succ n)x b i h))(U:derives G(ent(pars p)c' n z zl I h'))
 (H:derives G(sel p(Succ n)k(app f x)(stamp j a b)g))
 (C:derives G(moves cb k y l(app f x)(stamp j a b)(app fn z)(stamp J fl zl)))
 (carry:derives G(Imp(key Q true p(Succ n)f a i j)(key Q true p n fn fl i j))):
 derives G(key Q true p n fn fl I J).
Proof.
 pose (mm:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F).
 pose (source:=ArithmeticFusedOccurrenceCopyTreeLive.origin _ _ _ _ _ _ src).
 pose (ask:=ArithmeticFusedOccurrenceCopyPrices.read_entry G Q p(Succ n)f x a b i j c h ltac:(get mm) T (and_left _ _ _ source)).
 pose (kids:=ArithmeticOccurrenceCopyDescent.application G cb k y l f x a b j fn z fl zl J M C).
 pose (lex:=ArithmeticSelectedStampViews.application G(guard p)(p 9)(limit(p 1))(p 6)(Succ n)k f x a b j g ltac:(get mm) H).
 pose (price:=ArithmeticFusedOccurrenceCopyActiveGrades.child G p v s r P cb d n k y l g x b z zl c i h c' I h'
 F M room on T U (and_right _ _ _ lex)(and_right _ _ _ (and_right _ _ _ kids))).
 eapply ArithmeticFusedOccurrenceCopyRequests.move_key;[apply eq_reflexivity|apply eq_reflexivity|exact price|get kids|exact (imp_elim _ _ _ carry ask)].
Qed.
Definition pair G p n A t cv dom al bl i j cap bg bh (M:derives G(model p))
 (R:derives G(reading p n(lam A t)(bind cv dom al bl)i j))(H:derives G(ent p cap(Succ n)t bl bg bh)):
 derives G(And(Eq i dom)(Eq j bg)).
Proof.
 eapply (ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyInterface.language G true p(lam A t)(bind cv dom al bl)n i j);[exact R|].
 intros K f w mv bound data.
 change (derives K(side((ren f p)0)((ren f p)1)(rn f n)(rn f(lam A t))(rn f(bind cv dom al bl))(rn f i)(rn f j)w 0)) in data.
 rewrite ArithmeticBinaryConstructors.binary_rename in data;unfold bind in data;rewrite !ArithmeticCallSyntax.pair_rename in data.
 pose(w0:=fun h=>nth h [rn f A;rn f t;rn f cv;rn f al;rn f bl;rn f cap;rn f bh] Zero).
 pose (p0:=ren f p);pose (mm:=ArithmeticRankedOccurrenceInduction.lift_model G p K f mv M).
 eapply (ArithmeticFusedOccurrenceCopySweepChain.same_entry K p0 p0(rn f n)(rn f n)(lam(rn f A)(rn f t))(bind(rn f cv)(rn f dom)(rn f al)(rn f bl))
 (rn f i)(rn f j)(rn f dom)(rn f bg)w 0 w0 0 mm mm data).
 apply and_intro;[apply eq_reflexivity|apply and_intro;[apply eq_reflexivity|]].
 pose proof(mv _ H) as body;unfold ent in body;rewrite ArithmeticRankedRedexProgram.fact_rename in body;exact body.
Defined.
Definition lambda_header G Q p n A t cv dom al bl N B z CV DOM cl zl d bg bh e BG BH ag ah hf
 (M:derives G(model(pars p)))(old:derives G(good Q p n(lam A t)(bind cv dom al bl)))(oldbody:derives G(ent(pars p)d(Succ n)t bl bg bh))
 (root:derives G(ent(pars p)e N(lam B z)(bind CV DOM cl zl)CV hf))(ann:derives G(ent(pars p)e N B cl ag ah))
 (newbody:derives G(ent(pars p)e(Succ N)z zl BG BH))(I:derives G(Eq dom DOM))(J:derives G(Eq bg BG))
 (pull:backward G Q p n(lam A t)(bind cv dom al bl)N(lam B z)(bind CV DOM cl zl)):
 derives G(answers Q p N(lam B z)(bind CV DOM cl zl)(lam B z)(bind CV DOM cl zl)).
Proof.
 apply ArithmeticFusedOccurrenceCopyRequests.introduce;intros K f i j mv bi bj key0.
 pose (r:=ArithmeticFusedOccurrenceCopyTreeLive.origin _ _ _ _ _ _ old);pose proof (mv _ r) as oo;rewrite ArithmeticFusedOccurrenceCopyTree.local_ren in oo.
 pose (oldq:=pull K f i j mv bi bj key0);pose (ans:=ArithmeticFusedOccurrenceCopyRequests.use K Q true(ren f p)(rn f n)(rn f(lam A t))(rn f(bind cv dom al bl))(rn f(lam A t))(rn f(bind cv dom al bl))i j(and_right _ _ _ oo)bi bj oldq).
 assert (shape:derives K(ArithmeticFusedOccurrenceCopyHead.shape true(rn f(lam A t)))) by (rewrite ArithmeticBinaryConstructors.binary_rename;eapply ArithmeticFusedOccurrenceCopyHead.shape_at;apply eq_reflexivity).
 pose proof (imp_elim _ _ _ ans shape) as seen;change (derives K(reading(pars(ren f p))(rn f n)(rn f(lam A t))(rn f(bind cv dom al bl))i j)) in seen.
 rewrite ArithmeticBinaryConstructors.binary_rename in seen;unfold bind in seen;rewrite !ArithmeticCallSyntax.pair_rename in seen.
 pose (m:=ArithmeticRankedOccurrenceInduction.lift_model G(pars p)K f mv M).
 pose proof(mv _ oldbody) as body;unfold ent in body;rewrite ArithmeticRankedRedexProgram.fact_rename in body.
 assert (E:derives K(And(Eq i(rn f dom))(Eq j(rn f bg)))).
 { eapply (pair K (ren f(pars p))(rn f n)(rn f A)(rn f t)(rn f cv)(rn f dom)(rn f al)(rn f bl)i j(rn f d)(rn f bg)(rn f bh)m);[|exact body].
   rewrite (ArithmeticFusedOccurrenceCopyInterface.reading_ext (ren f(pars p))(pars(ren f p)) _ _ _ _ _);[exact seen|intros [|[|[|h]]];first[reflexivity|apply ArithmeticUniformStampObservers.rank_ren]]. }
 pose proof(mv _ root) as rr;pose proof(mv _ ann) as aa;pose proof(mv _ newbody) as bb;unfold ent in rr,aa,bb;rewrite ArithmeticRankedRedexProgram.fact_rename in rr,aa,bb.
 apply imp_intro,under.
 eapply (ArithmeticFusedOccurrenceCopyInterface.from_rows K(pars(ren f p))(rn f e)(rn f N)(rn f(lam B z))(rn f(bind CV DOM cl zl))(rn f CV)(rn f hf)(rn f B)(rn f z)(rn f cl)(rn f zl)i j(rn f ag)(rn f ah)(rn f BH)).
 - rewrite ArithmeticBinaryConstructors.binary_rename;apply eq_reflexivity.
 - unfold bind;rewrite !ArithmeticCallSyntax.pair_rename;apply ArithmeticCallCongruence.pair_equal;[|apply eq_reflexivity];apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|apply symmetry;eapply transitivity;[get E|exact (mv _ I)]].
 - unfold ent;cbn [pars];rewrite <-ArithmeticUniformStampObservers.rank_ren;exact rr.
 - unfold ent;cbn [pars];rewrite <-ArithmeticUniformStampObservers.rank_ren;exact aa.
 - eapply ArithmeticFactTransport.transport;[|unfold ent;cbn [pars];rewrite <-ArithmeticUniformStampObservers.rank_ren;exact bb];repeat first[split|apply eq_reflexivity|exact tt|apply symmetry;eapply transitivity;[get E|exact(mv _ J)]].
Defined.
End ArithmeticFusedOccurrenceCopyActivePrices.
Print Assumptions ArithmeticFusedOccurrenceCopyActivePrices.application.
Print Assumptions ArithmeticFusedOccurrenceCopyActivePrices.lambda_header.
