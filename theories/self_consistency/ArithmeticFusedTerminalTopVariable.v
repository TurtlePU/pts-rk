(** The newest variable of a physical sort-zero declaration remains typed
    after any permitted insertion. The code of the parent context is recovered
    in a small checker before constructing the actual zero lookup. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticTermTowerBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOriginalModelExistence ArithmeticSerializationBounds
 ArithmeticContextSerialization ArithmeticFusedContextRecovery ArithmeticLookupConstructors ArithmeticShiftConstructors
 ArithmeticScopeConstructors ArithmeticBinaryConstructors ArithmeticTypingOffsetSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetOperations ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext
 ArithmeticFusedFutureWindow ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedFutureGuardedLeaves ArithmeticFusedPhysicalVariable ArithmeticFusedTerminalProductSorts
 ArithmeticFusedCapturedNumerics ArithmeticFusedReentryCarrier ArithmeticFusedCapturedReturnFrame
 ArithmeticFusedGradedFunding ArithmeticFusedZeroSelection ArithmeticFusedZeroBinderPrice.
Module ArithmeticFusedTerminalTopVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module S0:=ArithmeticFusedTerminalProductSorts.ArithmeticFusedTerminalProductSorts.
Local Abbreviation s0:=(unary TSort (nc 0)). Local Abbreviation v0:=(unary TVar (nc 0)).
Local Abbreviation ext:=(binary GExtend). Local Abbreviation pi:=(binary TPi).
Local Abbreviation fact:=ArithmeticCheckerFacts.fact. Local Abbreviation model:=ArithmeticCheckerFacts.model.
Local Abbreviation lim:=ArithmeticSerializationBounds.limit.
Local Abbreviation small n D:=(ArithmeticFusedContextRecovery.capacity (invoke Context [n;D])).
Local Abbreviation X:=ArithmeticFusedCapturedNumerics.carrier.
Definition context_code G B R0 W0 T n D (mr:derives G (model B R0 (Succ B)))
 (mt:derives G (model W0 T (Succ W0))) (room:derives G (Le (lim (small n D)) W0))
 (ctx:derives G (fact R0 (Succ B) Context [n;D])):derives G (fact T (Succ W0) Code [D]).
Proof.
 pose proof (renaming _ _ S mr) as pr;rewrite ArithmeticCheckerFacts.model_rename in pr.
 pose proof (renaming _ _ S mt) as pt;rewrite ArithmeticCheckerFacts.model_rename in pt.
 pose proof (renaming _ _ S room) as pc;cbn [rename_formula] in pc;rewrite ArithmeticSerializationBounds.limit_rename in pc.
 pose proof (renaming _ _ S ctx) as pd;rewrite ArithmeticCheckerFacts.fact_rename in pd.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (small n D) (Succ (small n D)))|].
 unfold shift_formula;rewrite ArithmeticCheckerFacts.fact_rename.
 match goal with |-derives ?H _=>assert (mm:derives H (model (shift_term (small n D)) (Var 0) (Succ (shift_term (small n D))))) by (eapply and_right;apply here) end.
 eapply ArithmeticContextSerialization.context_code;[exact mm|relax pt|relax pc|].
 eapply ArithmeticFusedContextRecovery.recover;[relax pr|exact mm| |relax pd|apply reflexive].
 unfold shift_term;rewrite ArithmeticFusedContextRecovery.capacity_rename,ArithmeticCallSyntax.invoke_rename;apply reflexive.
Defined.
Definition heads n D:=ArithmeticFusedZeroSelection.sum [lim (small n D);invoke Shift [Zero;s0;s0];
 invoke Lookup [ext D s0;Zero;s0];invoke Scope [Succ n;v0];invoke Scope [n;pi s0 v0]].
Lemma heads_sub n D f:subst_term f (heads n D)=heads (subst_term f n) (subst_term f D).
Proof. unfold heads,ArithmeticFusedZeroSelection.sum;cbn [fold_right subst_term];rewrite ArithmeticSerializationBounds.limit_subst,ArithmeticFusedContextRecovery.capacity_subst,!ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma fits:ArithmeticTermTowerBounds.height (heads (Var 0) (Var 1))<=1706.
Proof. vm_compute;lia. Qed.
Section Physical.
Context (G:list formula) (s:setup) (v:frame) (w Z:term) (r:R.ready G s v w Z).
Let st:=R.facts r R.Started. Let m:=ArithmeticFusedFutureWindow.prefix G s v st.
Let P:=target s. Let n:=depth v. Let D:=context v.
Let orig:=ArithmeticTypingOffsetSetup.source_original _ _ m.
Definition paid:derives G (Le (heads n D) (Q.src_bound P)).
Proof.
 eapply transitive;[|exact (ArithmeticFusedGradedFunding.source_credit G s)].
 eapply transitive;[eapply ArithmeticFusedZeroBinderPrice.two;[exact heads_sub|reflexivity| |]|apply ArithmeticTermTowerBounds.height_monotone;exact fits].
 - eapply transitive;[exact (S0.depth_bound G s v w Z r)|exact (ArithmeticFusedGradedFunding.bound_in G s)].
 - eapply transitive;[exact (ArithmeticFusedCapturedReturnFrame.physical G s v st)|apply ArithmeticFusedReentryCarrier.data].
Defined.
Local Ltac pay:=eapply transitive;[|exact paid];unfold heads;ArithmeticFusedZeroSelection.pick.
Context (active:derives G (Le (Succ Zero) (duration s))).
Let grade:=S0.zero_grade G s v w Z r active.
Definition lookup:derives G (fact (Q.scope_table P) (Succ (Q.scope_bound P)) Lookup [ext D s0;Zero;s0]).
Proof.
 eapply ArithmeticTypingOffsetModels.old_scope_fact;[exact m|].
 eapply ArithmeticLookupConstructors.zero;[exact orig| | |pay].
 - eapply context_code;[exact (ArithmeticTypingOffsetModels.scope_original _ _ m)|exact orig|pay|exact (ArithmeticFusedFutureGuardedLeaves.context_scope _ _ _ st)].
 - eapply (ArithmeticShiftConstructors.copy _ false _ _ _ _ Zero);[exact orig|exact grade|apply eq_reflexivity|pay].
Defined.
Definition latest:derives G (W.all (ArithmeticFusedFutureGuardedFrame.worlds s v) (Succ n) (ext D s0) v0 s0).
Proof.
 eapply (ArithmeticFusedPhysicalVariable.terminal _ _ _ _ _ _ (nc 0) Zero);[exact m|].
 apply and_intro;[apply eq_reflexivity|apply and_intro;[eapply ArithmeticTypingOffsetOperations.old_offset_fact;[exact m|exact grade]|]].
 apply and_intro;[exact lookup|apply ArithmeticSuccessorDeductions.successor_monotone,zero].
Defined.
Definition variable_scope:derives G (fact (Q.src_original P) (Succ (Q.src_bound P)) Scope [Succ n;v0]).
Proof. eapply (ArithmeticScopeConstructors.leaf _ true _ _ _ _ Zero);[exact orig|exact grade|apply ArithmeticSuccessorDeductions.successor_monotone,zero|pay]. Defined.
Definition product_scope:derives G (fact (Q.src_original P) (Succ (Q.src_bound P)) Scope [n;pi s0 v0]).
Proof. eapply (ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.PiNode);[exact orig|exact (S0.sort_scope G s v w Z r active)|exact variable_scope|pay]. Defined.
End Physical.
End ArithmeticFusedTerminalTopVariable.
Print Assumptions ArithmeticFusedTerminalTopVariable.latest.
