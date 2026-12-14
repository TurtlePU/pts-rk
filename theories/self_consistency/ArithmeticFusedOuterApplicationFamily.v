(** Reconstruct the physical application in every accepted sixteen-coordinate
    frame. Its parent normality and lookup state come from the actual queried
    row. The five earlier typings, readbacks and substitution travel with it. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticFusedZeroSelection ArithmeticFusedZeroSelectionActions StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext
 ArithmeticFusedFutureFamilyInstance ArithmeticFusedFutureFamilySetup ArithmeticFusedFutureFamilyBinder
 ArithmeticFusedFutureSourceMemory ArithmeticFusedGradedLookup ArithmeticFusedFramedFunding ArithmeticFusedOuterGrade
 ArithmeticFusedFutureBinderInputs ArithmeticFusedOuterWindow ArithmeticFusedOuterBinderInputs ArithmeticFusedOuterBinderBranches
 ArithmeticFusedPrepaidBudgetScale ArithmeticFusedIndexedMemoryFamily ArithmeticBinaryConstructors ArithmeticOffsetIdentityBudget
 ArithmeticFusedOuterApplicationChildren ArithmeticFusedApplicationRange ArithmeticFusedZeroFrameWitnesses ArithmeticFusedCapturedNumerics.
Module ArithmeticFusedOuterApplicationFamily.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation rn:=rename_term. Local Abbreviation app:=(binary TApp).
Local Abbreviation stage:=ArithmeticFusedOuterApplicationChildren.stage.
Local Abbreviation premises:=ArithmeticFusedOuterApplicationChildren.premises.
Local Abbreviation family:=ArithmeticFusedOuterApplicationChildren.family.
Local Abbreviation result:=ArithmeticFusedOuterBinderInputs.result.
Local Abbreviation seed:=ArithmeticFusedFramedFunding.seed.
Local Abbreviation abs0:=ArithmeticFusedPrepaidBudgetScale.absolute.
Local Abbreviation stride:=ArithmeticFusedPrepaidBudgetScale.stride.
Local Abbreviation x0:=ArithmeticFusedCapturedNumerics.carrier.
Local Abbreviation mv0:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation normal:=ArithmeticFusedFutureFamilyBinder.normal.
Local Abbreviation pm:=ArithmeticFusedOuterApplicationChildren.map.

Record scene G O s v w cash Z M j T L g (p:nat->term):=Scene {
 earlier:stage G O s (source_depth v) (target_depth v) w cash Z M j T L (remaining v) g;
 source:premises G (origin s) L p;
 arity_eq:arity v=p 0; domain_eq:domain v=p 1;
 ready:ArithmeticFusedFutureFamilyContext.ready G s v w Z;
 model:derives G (conditions O);
 credit:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s));
 old_width:derives G (Le (ArithmeticFusedZeroSelection.old O) (width s));
 table_room:derives G (Le (ArithmeticFusedApplicationRange.capacity s) Z);
 step_fits:derives G (Le (stride O) (Succ M));
 lookup:derives G (ArithmeticFusedGradedLookup.state (target s) (seed s) (abs0 O g) (depth v) (context v));
 memory:derives G (ArithmeticFusedFutureSourceMemory.memory O s v);
 normalized:derives G (normal s (arity v) (app (p 2) (p 3))) }.
Arguments earlier {G O s v w cash Z M j T L g p} _. Arguments source {G O s v w cash Z M j T L g p} _.
Arguments arity_eq {G O s v w cash Z M j T L g p} _. Arguments domain_eq {G O s v w cash Z M j T L g p} _.
Arguments ready {G O s v w cash Z M j T L g p} _. Arguments model {G O s v w cash Z M j T L g p} _.
Arguments credit {G O s v w cash Z M j T L g p} _. Arguments table_room {G O s v w cash Z M j T L g p} _.
Arguments old_width {G O s v w cash Z M j T L g p} _.
Arguments step_fits {G O s v w cash Z M j T L g p} _.
Arguments lookup {G O s v w cash Z M j T L g p} _. Arguments memory {G O s v w cash Z M j T L g p} _.
Arguments normalized {G O s v w cash Z M j T L g p} _.
Definition carry G H f O s v w cash Z M j T L g p (move:mv0 G H f) (a:scene G O s v w cash Z M j T L g p):
 scene H (rename_parameters f O) (move_setup f s) (move_frame f v) (rn f w) (rn f cash) (rn f Z) (rn f M)
 (rn f j) (rn f T) (rn f L) (rn f g) (pm f p).
Proof.
 constructor.
 - exact (ArithmeticFusedOuterApplicationChildren.move_stage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ move (earlier a)).
 - exact (ArithmeticFusedOuterApplicationChildren.move_premises _ _ _ _ _ _ move (source a)).
 - change (rn f (arity v)=rn f (p 0));rewrite (arity_eq a);reflexivity.
 - change (rn f (domain v)=rn f (p 1));rewrite (domain_eq a);reflexivity.
 - exact (ArithmeticFusedFutureFamilyContext.transport _ _ _ _ _ _ _ move (ready a)).
 - pose proof (move _ (model a)) as h;rewrite conditions_rename in h;exact h.
 - pose proof (move _ (credit a)) as h;cbn [rename_formula] in h;rewrite ArithmeticOffsetIdentityBudget.reserve_ren in h;exact h.
 - pose proof (move _ (old_width a)) as h;cbn [rename_formula] in h;rewrite ArithmeticFusedZeroSelectionActions.old_ren in h;exact h.
 - pose proof (move _ (table_room a)) as h;cbn [rename_formula] in h;rewrite ArithmeticFusedApplicationRange.capacity_ren in h;exact h.
 - exact (move _ (step_fits a)).
 - pose proof (move _ (lookup a)) as h;rewrite ArithmeticFusedGradedLookup.state_ren,target_ren,ArithmeticFusedOuterGrade.seed_ren in h;exact h.
 - pose proof (move _ (memory a)) as h;rewrite ArithmeticFusedFutureSourceMemory.memory_ren in h;exact h.
 - pose proof (move _ (normalized a)) as h;rewrite ArithmeticFusedFutureBinderInputs.normal_ren,ArithmeticBinaryConstructors.binary_rename in h;exact h.
Defined.
Definition bound G O s v w cash Z M j T L g p (a:scene G O s v w cash Z M j T L g p):derives G (Le g (x0 s)).
Proof. exact (ArithmeticFusedOuterBinderBranches.index G s g j (ArithmeticFusedOuterApplicationChildren.grade (earlier a))). Defined.
Definition observer G O s v w cash Z M j T L g p (a:scene G O s v w cash Z M j T L g p):derives G (Le (normal_bound O) (x0 s)).
Proof. exact (ArithmeticFusedOuterBinderBranches.observer G O s (credit a)). Defined.

Definition physical:=forall G O s v w cash Z M j T L g p,scene G O s v w cash Z M j T L g p->
 derives G (result O s v g (app (p 2) (p 3)) (p 6)).
Definition spec (closed:physical) G O s k n w cash Z M j T L e g p
 (b:stage G O s k n w cash Z M j T L e g) (a:premises G (origin s) L p)
 (mo:derives G (conditions O)) (price:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (source_price:derives G (Le (ArithmeticFusedZeroSelection.old O) (width s)))
 (room:derives G (Le (ArithmeticFusedApplicationRange.capacity s) Z)) (fit:derives G (Le (stride O) (Succ M))):
 derives G (ArithmeticFusedIndexedMemoryFamily.spec (family O s k n w e Z g) (p 0) (p 1) (app (p 2) (p 3)) (p 6)).
Proof.
 apply ArithmeticFusedIndexedMemoryFamily.introduce;intros H f move coords bs state nf.
 unfold family in state,nf|-*;rewrite ArithmeticFusedOuterBinderInputs.family_ren in state,nf|-*.
 rewrite ArithmeticBinaryConstructors.binary_rename in nf|-*.
 pose (s':=move_setup f s);pose (q:=ArithmeticFusedFutureFamilyInstance.at_setup s' coords).
 pose (v:=ArithmeticFusedFutureFamilyInstance.at_frame (rn f k) (rn f n) (rn f e) coords (rn f (p 0)) (rn f (p 1))).
 pose (b':=ArithmeticFusedOuterApplicationChildren.move_stage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ move b).
 apply (closed H (rename_parameters f O) q v (rn f w) (rn f cash) (rn f Z) (rn f M) (rn f j) (rn f T) (rn f L) (rn f g) (pm f p)).
 constructor.
 - destruct b' as [cfg ih tab prev last paid ix];constructor;[|exact ih|exact tab|exact prev|exact last|exact paid|exact ix].
   destruct cfg as [x y z h];constructor;assumption.
 - exact (ArithmeticFusedOuterApplicationChildren.move_premises _ _ _ _ _ _ move a).
 - reflexivity.
 - reflexivity.
 - eapply ArithmeticFusedFutureFamilySetup.at_frame;[|exact bs|exact (and_left _ _ _ (and_left _ _ _ state))].
   eapply (ArithmeticFusedOuterWindow.configure _ _ _ _ _ _ _ _ (ArithmeticFusedOuterApplicationChildren.configured b')).
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact (ArithmeticFusedOuterApplicationChildren.space b')].
 - pose proof (move _ mo) as h;rewrite conditions_rename in h;exact h.
 - pose proof (move _ price) as h;cbn [rename_formula] in h;rewrite ArithmeticOffsetIdentityBudget.reserve_ren in h;exact h.
 - pose proof (move _ source_price) as h;cbn [rename_formula] in h;rewrite ArithmeticFusedZeroSelectionActions.old_ren in h;exact h.
 - pose proof (move _ room) as h;cbn [rename_formula] in h;rewrite ArithmeticFusedApplicationRange.capacity_ren in h;exact h.
 - exact (move _ fit).
 - exact (and_right _ _ _ (and_left _ _ _ state)).
 - exact (and_right _ _ _ state).
 - exact nf.
Defined.
End ArithmeticFusedOuterApplicationFamily.
Print Assumptions ArithmeticFusedOuterApplicationFamily.carry.
Print Assumptions ArithmeticFusedOuterApplicationFamily.spec.
