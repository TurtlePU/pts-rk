(** Recover the physical typing and every ordinary future prefix of the
    actual compact outputs by observing their residual validity. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticBinderPrefixes ArithmeticCheckerProgram
 ArithmeticModelCarrier ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticHereditaryNormal ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax ArithmeticTypedDestinationCarriers
 ArithmeticWorkerSourceScope ArithmeticWorkerConstructionSetup ArithmeticOffsetSubstitutionSetup
 ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetModels ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticFusedFuturePhysicalChild ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureFamilyContext
 ArithmeticFusedFutureCurrent ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureComputedEntry
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureTyping ArithmeticFusedFutureGuardedPrefixes
 ArithmeticFusedFutureGuardedCompletion ArithmeticFusedInsertionPaths ArithmeticFusedGradedResult
 ArithmeticFusedResidualObservation ArithmeticFusedPathClosure ArithmeticFusedCapturedReturnEdge ArithmeticFusedOuterNeutralScope.
Module ArithmeticFusedOuterNeutralJoint.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation rr J v t u:=(replaced J (Succ Zero) (depth v) (env v) t u).
Local Abbreviation obs s v seed g u V:=(ArithmeticFusedResidualObservation.validity
 (ArithmeticFusedFutureGuardedFrame.worlds s v) seed g (ArithmeticFusedGradedResult.root (local s v) u V)).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Section Frame.
Context (G:list formula) (s:setup) (v:frame) (w z:term) (ready:ArithmeticFusedFutureFamilyContext.ready G s v w z).
Let st:=ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.Started.
Let cc:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ st)))).
Let cm:=and_left _ _ _ (and_right _ _ _ (ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.Funding)).
Let mk:=ArithmeticWorkerConstructionSetup.source_conditions _ _ cm.
Let mj:=ArithmeticFusedFutureGuardedCompletion.target_model G s v st.
Let en:derives G (ArithmeticHereditaryNormalSyntax.environment (K s) (depth v) (env v)).
Proof. field (ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.Profile). Defined.

Definition now:derives G (ArithmeticFusedFutureCurrent.local (local s v)).
Proof.
 pose proof (ArithmeticFusedFutureFamilyContext.width_eq ready) as hw;
 pose proof (ArithmeticFusedFutureFamilyContext.bound_eq ready) as hm.
 destruct s as [O N W maps a R0 Nc Rw Iw q C0 D0 width0 m credit h].
 cbn [width bound duration] in hw,hm;subst width0 m.
 exact (ArithmeticFusedFuturePhysicalChild.now G O N W maps a R0 Nc Rw Iw q C0 D0 w h v credit st
   (ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.Window)).
Defined.
Definition scope t u (r:derives G (rr (K s) v t u)):
 derives G (ArithmeticTypingOffsetOrigin.type_scope (target s) (depth v) u).
Proof.
 exact (ArithmeticFusedCapturedReturnEdge.scope_output G s v st
  (ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.Funding)
  (Succ Zero) (depth v) (env v) t u en r).
Defined.
Definition promote t u (r:derives G (rr (K s) v t u)):derives G (rr (interpretation s) v t u).
Proof. eapply (ArithmeticTypedDestinationCarriers.worker _ (K s) (interpretation s) ArithmeticHereditaryProgram.Replace);
 [exact mk|exact mj|field cc|field cc|exact r]. Defined.

Definition join t A u V seed g (ru:derives G (rr (K s) v t u)) (rv:derives G (rr (K s) v A V))
 (valid:derives G (obs s v seed g u V))
 (head:derives G (ArithmeticTypedReplacementSyntax.head_change (classifier s) (Succ Zero) (arity v) (domain v) t A u)):
 derives G (ArithmeticFusedFutureComputedEntry.joined (local s v) t A u V).
Proof.
 pose proof (scope t u ru) as su;pose proof (scope A V rv) as sv.
 pose proof (ArithmeticFusedOuterNeutralScope.node_bound_scoped G s v u V st su sv) as size.
 pose proof (ArithmeticFusedResidualObservation.at_zero _ _ _ _ _ _
  (ArithmeticFusedResidualObservation.observe _ _ seed g _ Zero (depth v) (context v) u V valid
   (ArithmeticFusedPathClosure.identity _ _ _ _ size))) as guarded.
 pose proof (ArithmeticFusedFutureGuardedPrefixes.ordinary G _ (insertion v) (depth v) (context v) u V
  (ArithmeticFusedFutureGuardedCompletion.ready G s v (ArithmeticFusedFutureFamilyContext.price_eq ready)
   (ArithmeticFusedFutureFamilyContext.bound_eq ready) st) guarded) as future.
 pose proof (and_left _ _ _ now) as interp;pose proof (and_right _ _ _ now) as current.
 pose proof (ArithmeticFusedFutureTyping.install G (ArithmeticFusedFutureWorldEnvironment.prefixes (local s v))
  (interpretation s) (depth v) (context v) u V (and_left _ _ _ interp) su sv future) as supported.
 pose proof (ArithmeticFusedFutureTyping.use _ _ _ _ _ _ _ _ _ _ _ supported
   ltac:(field current) ltac:(field current) ltac:(field current)) as typed.
 assert (envJ:derives G (ArithmeticHereditaryNormalSyntax.environment (interpretation s) (depth v) (env v))).
 { eapply (ArithmeticTypedDestinationCarriers.normal_environment _ (K s) (interpretation s));
   [exact mk|exact mj|field cc|field cc|field cc|exact en]. }
 pose proof (promote t u ru) as pu.
 apply and_intro;[|apply and_intro;[apply and_intro;assumption|apply and_intro;[apply and_intro;assumption|exact future]]].
 apply and_intro;[exact pu|apply and_intro;[exact (promote A V rv)|apply and_intro]].
 - eapply ArithmeticBinderPrefixes.first;[apply arithmetic,addition_zero|exact typed].
 - apply and_intro;[exact (ArithmeticHereditaryNormal.replace_normal _ _ _ _ _ _ _ mj pu envJ)|exact head].
Defined.
End Frame.
End ArithmeticFusedOuterNeutralJoint.
Print Assumptions ArithmeticFusedOuterNeutralJoint.join.
