(** The receiving six-rule WF alone supplies scope of the new declaration.
    Its hidden erasure can live in a much wider donor. Recover the original
    scope in the fixed shift bank at a price depending only on n and C. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticContextInsertionSyntax ArithmeticScopePolynomialRecovery ArithmeticScopeCarrier ArithmeticContextConstructors
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallSyntax ArithmeticBinaryConstructors.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptProbeTelescope Require DomainRow.
From ManuscriptProbeDepth Require DomainScope.
From ManuscriptSignedShift Require Allocated.
From ManuscriptErasureShift Require Import Resources.
From ManuscriptOperandWeakening Require Install.
From ManuscriptOperandScope Require Telescope.
From ManuscriptOperandInsertion Require Grades TelescopePrice.
From ManuscriptOperandWalk Require Import WalkCalls.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=TypingProgram.extend.
Local Abbreviation wf:=VariablePremises.wf.
Definition price b:=ArithmeticScopePolynomialRecovery.capacity(ArithmeticScopeCarrier.scope_limit b).
Lemma price_fit G b:derives G(Le(price b)(Workspace.price b)).
Proof. pose proof(Workspace.pay G(price(Var 0))(fun _=>b)b ltac:(vm_compute;lia)(fun _=>reflexive _ _))as h.
 unfold price in h;rewrite ArithmeticScopePolynomialRecovery.capacity_subst,ArithmeticScopeCarrier.scope_limit_subst in h;exact h. Qed.
Lemma compact G V H W R X P b n C e
 (old:derives G(TypingProgram.model V R(Succ W)H))(raw0:derives G(model W R(Succ W)))
 (dst:derives G(model X P(Succ X)))(space:derives G(Le(Workspace.price b)X))
 (dn:derives G(Le n b))(dc:derives G(Le C b))(er:derives G(erases V H n C e)):
 derives G(scope X P n C).
Proof.
 pose(U:=Add W(ArithmeticScopeCarrier.scope_limit V)).
 eapply(Allocated.raw_table G U);intros J f m S small aux.
 pose proof(m _ old)as om;rewrite TypingViews.model_ren in om.
 pose proof(m _ raw0)as rm;pose proof(m _ dst)as dest;rewrite model_rename in rm,dest.
 pose proof(m _ er)as code;rewrite erases_ren in code.
 unfold U in aux;cbn[rename_term]in aux;rewrite ArithmeticScopeCarrier.scope_limit_rename in aux.
 pose(sc:=DomainScope.scope _ _ _ _ _ _ _ om rm aux (ArithmeticAdditionCancellation.extend_right _ _ _)
    (ArithmeticDigitBounds.extend_left _ _ _)_ _ _ code).
 pose proof(m _ space)as sp;cbn[rename_formula]in sp;unfold Workspace.price in sp;rewrite ArithmeticTermTowerBounds.iterate_rename in sp.
 unfold scope,ShiftFrame.raw;rewrite fact_rename.
 exact(ArithmeticScopePolynomialRecovery.from_fields _ _ _ _ _ (rn f b)(rn f n)(rn f C)aux dest
    (transitive _ _ _ _ (price_fit _ _)sp)sc(m _ dn)(m _ dc)).
Qed.
Lemma declaration G p n D E C j(S:support G p)(n0:derives G(Le n(p 17)))(c0:derives G(Le C(p 17)))
 (well:derives G(wf(p 10)(p 11)(Succ n)(ext D C)(ext E j))):derives G(scope(p 6)(p 7)n C).
Proof.
 pose(M:=base _ _(funds S)).
 eapply(DomainRow.with_erasure G _ _ _ _ n D E C j _ (target_six _ _ M)well);intros J f mv y er.
 pose(A:=move _ _ _ _ mv S);pose(m0:=base _ _(funds A)).
 unfold scope,ShiftFrame.raw;rewrite fact_rename.
 exact(compact _ _ _ _ _ _ _ (rn f(p 17))_ _ _ (target_six _ _ m0)(target_raw _ _ m0)(shift_raw _ _ m0)(address_room A)(mv _ n0)(mv _ c0)er).
Qed.
Theorem root G p n D E C j c s A g(S:support G p)(src:derives G(GradeInduction.typed(p 0)(p 1)n D E c s A g))
 (sizes:Install.fit G(p 16)[C;j;ext D C;ext E j])
 (well:derives G(wf(p 10)(p 11)(Succ n)(ext D C)(ext E j)))
 (ins:derives G(ArithmeticContextInsertionSyntax.insertion(p 19)(Succ(p 18))n D Zero(ext D C))):
 derives G(frame p n D E Zero(ext D C)(ext E j)).
Proof.
 pose(M:=base _ _(funds S));pose(zb:=transitive _ _ _ _ (ArithmeticPairSquaring.lower G(p 16))(shifted_room S)).
 pose(nb:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 src)(transitive _ _ _ _ (source_room S)zb)).
 pose(cb:=transitive _ _ _ _(sizes C ltac:(cbn;auto))zb).
 pose(sc:=declaration G p n D E C j S nb cb well).
 pose(oc:=Telescope.from_typing _ (bank p)_ _ _ _ _ _ _ (funds S)src).
 pose(dc:=ShiftFrame.copy _ _ _ _ _ _ _ (mid_shift _ _ M)(scope_raw _ _ M)(shift_raw _ _ M)oc).
 assert(q:derives G(Le(invoke Context[Succ n;ext D C])(Workspace.price(p 17)))).
 { pose proof(Workspace.pay G(invoke Context[Succ(Var 0);Var 1])(fun i=>nth i[n;ext D C]Zero)(p 17)
   ltac:(vm_compute;lia)(Install.at_field G(p 17)[n;ext D C] ltac:(collect;first[exact nb|exact(transitive _ _ _ _(sizes (ext D C)ltac:(cbn;tauto))zb)])))as paid.
   rewrite ArithmeticCallSyntax.invoke_subst in paid;exact paid. }
 unfold frame;apply and_intro;[apply zero|];apply and_intro;[apply TelescopePrice.initial;apply sizes;cbn;tauto|].
 apply and_intro;[exact well|];apply and_intro;[exact(ArithmeticContextConstructors.extension _ _ _ _ _ _ (shift_raw _ _ M)dc sc(transitive _ _ _ _ q(address_room S)))|].
 apply and_intro;[exact ins|];eapply(Grades.initial _ (bank p) _ _ (funds S));
 [exact(physical _ _ S _ (Workspace.field _ _ _ _ _ 2 src))|exact(transitive _ _ _ _ (sizes j ltac:(cbn;tauto))(transitive _ _ _ _ zb(base_room _ _ S)))].
Qed.
Print Assumptions root.
