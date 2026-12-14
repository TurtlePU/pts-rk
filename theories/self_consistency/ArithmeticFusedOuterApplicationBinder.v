(** Query the open application codomain below the binder created by the
    actual earlier domain result. Its worker, shifted environment and
    lookup state are those of that same result and selected horizon. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureWindow
 ArithmeticFusedFutureFamilyBinder ArithmeticFusedFutureSourceNormality ArithmeticFusedFutureTypingDepth
 ArithmeticFusedFutureApplicationInputs ArithmeticFusedFuturePhysicalBinder ArithmeticFusedOuterBinderFrame
 ArithmeticFusedFutureTypedBinder ArithmeticFusedFutureBinderReturn ArithmeticFusedFutureGuardedResult ArithmeticFusedGradedLookup
 ArithmeticFusedOuterApplicationFamily ArithmeticFusedOuterApplicationWindow ArithmeticFusedOuterApplicationChildren
 ArithmeticFusedPrepaidBudgetScale ArithmeticFusedPrepaidBudgetBinder ArithmeticFusedPrepaidBudget
 ArithmeticFusedFramedFunding ArithmeticFusedOuterBinderInputs ArithmeticFusedOuterBinderValidity ArithmeticFusedFutureComputedEntry.
Module ArithmeticFusedOuterApplicationBinder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation scene:=ArithmeticFusedOuterApplicationFamily.scene.
Local Abbreviation abs0:=ArithmeticFusedPrepaidBudgetScale.absolute. Local Abbreviation stride:=ArithmeticFusedPrepaidBudgetScale.stride.
Local Abbreviation seed:=ArithmeticFusedFramedFunding.seed. Local Abbreviation sort:=(unary TSort). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation known:=ArithmeticFusedFutureFamilyContext.facts. Local Abbreviation ready:=ArithmeticFusedFutureFamilyContext.ready.
Local Abbreviation narrow:=ArithmeticFusedFutureWindow.narrow. Local Abbreviation point:=ArithmeticFusedOuterBinderInputs.point.
Local Abbreviation result:=ArithmeticFusedOuterBinderInputs.result.
Section TypedBinder.
Context (G:list formula) (O:parameters) (s:setup) (v:frame) (w cash Z M j T L g:term) (p:nat->term)
 (a:scene G O s v w cash Z M j T L g p).
Let dt:=ArithmeticFusedOuterApplicationWindow.typed _ _ _ _ _ _ _ _ _ _ _ _ _ a ArithmeticFusedFutureApplicationInputs.Domain.
Let ct:=ArithmeticFusedOuterApplicationWindow.typed _ _ _ _ _ _ _ _ _ _ _ _ _ a ArithmeticFusedFutureApplicationInputs.Range.
Let nt:=ArithmeticFusedOuterApplicationWindow.normals _ _ _ _ _ _ _ _ _ _ _ _ _ a ArithmeticFusedFutureApplicationInputs.Domain.
Let nc:=ArithmeticFusedOuterApplicationWindow.normals _ _ _ _ _ _ _ _ _ _ _ _ _ a ArithmeticFusedFutureApplicationInputs.Range.
Definition domain_typed:derives G (typing (origin s) (arity v) (domain v) (p 4) (sort (p 9))).
Proof. rewrite (ArithmeticFusedOuterApplicationFamily.arity_eq a),(ArithmeticFusedOuterApplicationFamily.domain_eq a);exact dt. Defined.
Definition range_typed:derives G (typing (origin s) (Succ (arity v)) (ext (domain v) (p 4)) (p 5) (sort (p 11))).
Proof. rewrite (ArithmeticFusedOuterApplicationFamily.arity_eq a),(ArithmeticFusedOuterApplicationFamily.domain_eq a);exact ct. Defined.
Variables (e I level Y V:term).
Let v':=narrow v e I.
Context (r:ready G s v' w Z) (dom:derives G (point O s v' level (p 4) (sort (p 9)) Y V)).
Let old:=known r ArithmeticFusedFutureFamilyContext.Started.
Let mo:=known r ArithmeticFusedFutureFamilyContext.OriginModel.
Let ordinary:=ArithmeticFusedOuterBinderValidity.ordinary G O s v' (abs0 O level) (p 4) (sort (p 9)) Y V dom.
Definition allocation:derives G (ArithmeticFusedFuturePhysicalBinder.step_for true s v' (p 4) Y).
Proof.
 eapply (ArithmeticFusedFutureFamilyBinder.allocate G s v' (p 4) (p 9) (p 10) Y V (p 5) (sort (p 11)));
 [exact (ArithmeticFusedFutureFamilyContext.clock_eq r)|exact mo|exact old|exact (known r ArithmeticFusedFutureFamilyContext.Retained)|
  exact (known r ArithmeticFusedFutureFamilyContext.TimeRoom)|exact (known r ArithmeticFusedFutureFamilyContext.RootWf)|exact domain_typed| |
  exact (ArithmeticFusedOuterApplicationChildren.outside (ArithmeticFusedOuterApplicationFamily.source a) ArithmeticFusedOuterApplicationChildren.DomainGrade)|
  exact ordinary|exact range_typed].
 change (derives G (ArithmeticFusedFutureFamilyBinder.normal s (arity v) (p 4))).
 rewrite (ArithmeticFusedOuterApplicationFamily.arity_eq a);exact nt.
Defined.
Definition lifted:derives G (ArithmeticFusedGradedLookup.state (target s) (seed s) (Succ (abs0 O g)) (Succ (depth v)) (ext (context v) Y)).
Proof.
 eapply (ArithmeticFusedOuterBinderFrame.extend G s v' w Z r O g (p 4) (p 9) Y V);
 [exact (ArithmeticFusedOuterApplicationFamily.lookup a)|exact (ArithmeticFusedOuterApplicationFamily.bound _ _ _ _ _ _ _ _ _ _ _ _ _ a)|
  exact (ArithmeticFusedOuterApplicationFamily.observer _ _ _ _ _ _ _ _ _ _ _ _ _ a)| |exact (and_left _ _ _ ordinary)].
 eapply ArithmeticFusedFutureTypingDepth.original_fact;[exact old|exact (ArithmeticFusedFutureSourceNormality.original G s v' _ _ mo old domain_typed)].
Defined.
Variables (q:nat->term) (H:term).
Let child:=ArithmeticFusedFutureBinderReturn.setup s v' q.
Let after:=ArithmeticFusedFutureBinderReturn.frame s v' (p 4) Y H e I.
Definition query (within:derives G (Le e (Add (stride O) (remaining v))))
 (fresh:derives G (conditions (ArithmeticFusedFutureBinderReturn.worker s v' q)))
 (joint:derives G (ArithmeticFusedFutureTypedBinder.joint s v' (p 4) Y q))
 (shift:derives G (ArithmeticFusedFutureTypedBinder.shifted_for true s v' (p 4) Y q H))
 (tables:forall i,i<4->derives G (Le (q i) (ArithmeticFusedFutureTypedBinder.reserve s))):
 derives G (result O child after (Succ g) (p 5) (sort (p 11))).
Proof.
 pose proof (ArithmeticFusedOuterApplicationChildren.strict _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
 (ArithmeticFusedOuterApplicationFamily.earlier a) (ArithmeticFusedOuterApplicationFamily.source a)
 ArithmeticFusedFutureApplicationInputs.Range e (stride O) within (ArithmeticFusedOuterApplicationFamily.step_fits a)) as ih.
 eapply (ArithmeticFusedOuterBinderFrame.query G s v' w Z r O (p 4) (p 9) Y V H (p 5) (sort (p 11)) (seed s) (abs0 O (Succ g)) q);
 [exact fresh|exact joint|exact shift|exact range_typed|exact (and_left _ _ _ ordinary)|exact (ArithmeticFusedOuterApplicationFamily.memory a)|
 exact tables| | |].
 - exact (ArithmeticFusedPrepaidBudget.promote_to _ _ _ _ _ _ _ (ArithmeticFusedPrepaidBudgetBinder.next_grade G O g) lifted).
 - change (derives G (ArithmeticFusedOuterApplicationChildren.child_spec O s (source_depth v) (target_depth v) w e Z (Succ g)
    p ArithmeticFusedFutureApplicationInputs.Range)) in ih.
   unfold ArithmeticFusedOuterApplicationChildren.child_spec in ih;cbn [ArithmeticFusedOuterApplicationChildren.ar ArithmeticFusedOuterApplicationChildren.ctx ArithmeticFusedOuterApplicationChildren.tm ArithmeticFusedOuterApplicationChildren.ty] in ih.
   rewrite <-(ArithmeticFusedOuterApplicationFamily.arity_eq a),<-(ArithmeticFusedOuterApplicationFamily.domain_eq a) in ih;exact ih.
 - change (derives G (ArithmeticFusedFutureFamilyBinder.normal s (Succ (arity v)) (p 5))).
   rewrite (ArithmeticFusedOuterApplicationFamily.arity_eq a);exact nc.
Defined.
End TypedBinder.
End ArithmeticFusedOuterApplicationBinder.
Print Assumptions ArithmeticFusedOuterApplicationBinder.allocation.
Print Assumptions ArithmeticFusedOuterApplicationBinder.query.
