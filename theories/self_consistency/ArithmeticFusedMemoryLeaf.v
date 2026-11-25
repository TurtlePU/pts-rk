(** Selective lambda origins for the very witnesses of a residual leaf. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticArgumentPruning
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryFunctionLeaves ArithmeticTypedEnvironmentSyntax
 ArithmeticTypingOffsetParameters ArithmeticFusedBinderAssembly ArithmeticWorkerConstructionSetup ArithmeticOffsetIdentityBudget
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedFrame
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureLiftedReplay
 ArithmeticFusedFutureLeaves ArithmeticTypingLeafSteps ArithmeticFusedCapturedMemory ArithmeticFusedCapturedPrefix
 ArithmeticFusedFutureCompactChoice ArithmeticFusedFutureMapChoice ArithmeticFusedFutureSourceMemory
 ArithmeticFusedFutureVariableCapture ArithmeticTypedSort ArithmeticFusedSpineImages
 ArithmeticFusedMemoryResult ArithmeticFusedMemoryFamily ArithmeticFusedResidualResult ArithmeticFusedResidualVariable ArithmeticFusedGradedFamily
 ArithmeticFusedFutureFrameFamily ArithmeticFusedFutureFamilyInstance ArithmeticFusedFutureFamilyContext
 ArithmeticFusedFutureLiftedBudget ArithmeticFusedFuturePhysicalChild ArithmeticFusedEnvironmentWidth
 ArithmeticFusedFuturePhysicalAssembly ArithmeticFusedZeroSelection ArithmeticFusedGradedFamilyRoot ArithmeticFusedGradedFunding
 ArithmeticFusedFutureFamilyLeaves ArithmeticFusedGradedLookup.
Module ArithmeticFusedMemoryLeaf.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation rn := rename_term.
Local Abbreviation joined := ArithmeticFusedFutureComputedEntry.joined.
Local Abbreviation K s := (ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation uv kind a := (unary (ArithmeticTypingLeafSteps.tag kind) a).
Local Abbreviation memory := ArithmeticFusedFutureSourceMemory.memory.
Local Abbreviation funded s := (ArithmeticFusedFutureCompactChoice.funded (maps s) (worker s) (width s) (duration s)).
Local Ltac field H := first [exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in field t].

Definition selective O s v t u V := ArithmeticFusedCapturedMemory.selective O (K s) (source s)
 (ArithmeticFusedCapturedPrefix.target s v) (bound s) (tick v) (depth v) (context v) t u V.
Lemma selective_ren O s v t u V f : rename_formula f (selective O s v t u V) =
 selective (rename_parameters f O) (move_setup f s) (move_frame f v) (rn f t) (rn f u) (rn f V).
Proof.
 unfold selective;rewrite ArithmeticFusedCapturedMemory.selective_ren,ArithmeticFusedCapturedPrefix.target_ren,source_ren;reflexivity.
Qed.

Definition sort G O s v a A u V (h:derives G (start s v))
 (out:derives G (joined (local s v) (uv false a) A u V)):
 derives G (selective O s v (uv false a) u V).
Proof.
 assert (rr:derives G (ArithmeticFusedFutureLiftedReplay.input (classifier s) (physical s) (K s)
   (bound s) (arity v) (domain v) (depth v) (env v))) by (field h).
 apply ArithmeticFusedCapturedMemory.selective_rigid.
 eapply (ArithmeticFusedSpineImages.transfer G (uv false a) u);[|apply ArithmeticTypedSort.not_lambda].
 eapply (ArithmeticHereditaryFunctionLeaves.sort_value _ (ArithmeticFusedBinderAssembly.worker (K s))
   (Succ Zero) (depth v) (env v));[|field (and_left _ _ _ (and_right _ _ _ out))].
 eapply ArithmeticFusedBinderAssembly.functional;field (and_left _ _ _ rr).
Defined.

Definition variable G O s v a A u V
 (size:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (mo:derives G (conditions (origin s))) (mc:derives G (conditions O))
 (fund:derives G (funded s)) (reserve:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (h:derives G (start s v)) (st:derives G (stored_for true s v)) (mem:derives G (memory O s v))
 (ty:derives G (typing (origin s) (arity v) (domain v) (uv true a) A))
 (out:derives G (joined (local s v) (uv true a) A u V)):
 derives G (selective O s v (uv true a) u V).
Proof.
 eapply (ArithmeticFusedFutureLeaves.read _ true (origin s) (arity v) (domain v) a A);[exact mo|exact ty|].
 intros J f mv i num info.
 pose proof (mv _ mo) as mm;rewrite conditions_rename in mm.
 pose proof (mv _ mc) as cc;rewrite conditions_rename in cc.
 pose proof (mv _ fund) as ff;rewrite ArithmeticFusedFutureCompactChoice.funded_ren in ff.
 pose proof (mv _ reserve) as res;cbn [rename_formula] in res;rewrite ArithmeticOffsetIdentityBudget.reserve_ren in res.
 pose proof (mv _ h) as hh;rewrite start_ren in hh.
 pose proof (mv _ st) as ss;rewrite stored_ren_for in ss.
 pose proof (mv _ mem) as mem';rewrite ArithmeticFusedFutureSourceMemory.memory_ren in mem'.
 pose proof (mv _ out) as oo;rewrite ArithmeticFusedFutureComputedEntry.joined_ren,local_ren,ArithmeticArgumentPruning.unary_rename in oo.
 rewrite selective_ren,ArithmeticArgumentPruning.unary_rename.
 apply imp_intro,imp_intro.
 eapply (ArithmeticFusedFutureVariableCapture.remember _ (rename_parameters f O) (move_setup f s)
   (move_frame f v) (rn f a) i (rn f A) (rn f u) (rn f V)).
 - change (rn f (bound s)=ArithmeticFusedFutureMapChoice.visible (rn f (width s)) (rn f (duration s))).
   rewrite size,ArithmeticFusedFutureMapChoice.visible_ren;reflexivity.
 - do 2 apply under;exact mm.
 - do 2 apply under;exact cc.
 - do 2 apply under;exact ff.
 - do 2 apply under;exact res.
 - do 2 apply under;exact hh.
 - do 2 apply under;exact ss.
 - do 2 apply under;exact mem'.
 - do 2 apply under;exact num.
 - do 2 apply under;field info.
 - do 2 apply under;field info.
 - do 2 apply under;exact oo.
 - apply here.
Defined.

Local Abbreviation worlds := ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation result O s v := (ArithmeticFusedMemoryResult.result O (source s) (tick v) (local s v) (worlds s v)).
Local Abbreviation residual s v := (ArithmeticFusedResidualResult.result (local s v) (worlds s v)).
Definition attach G O s v b seed g kind a A
 (size:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (mo:derives G (conditions (origin s))) (mc:derives G (conditions O))
 (fund:derives G (funded s)) (reserve:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (h:derives G (start s v)) (st:derives G (stored_for true s v)) (mem:derives G (memory O s v))
 (ty:derives G (typing (origin s) (arity v) (domain v) (uv kind a) A))
 (out:derives G (residual s v b seed g (uv kind a) A)):
 derives G (result O s v b seed g (uv kind a) A).
Proof.
 unfold ArithmeticFusedMemoryResult.result,ArithmeticFusedResidualResult.result in *.
 eapply (ArithmeticBoundedBlockMapping.map_block 2 b);[|exact out].
 apply and_intro;[apply here|].
 unfold ArithmeticFusedMemoryResult.selective.
 match goal with |-derives ?J _ => change (derives J (ArithmeticFusedCapturedMemory.selective (up_parameters 2 O) (up_parameters 2 (K s))
   (ArithmeticTypingOffsetParameters.up_parameters 2 (source s))
   (ArithmeticTypingOffsetParameters.up_parameters 2 (ArithmeticFusedCapturedPrefix.target s v))
   (up 2 (bound s)) (up 2 (tick v)) (up 2 (depth v)) (up 2 (context v)) (up 2 (uv kind a)) (Var 1) (Var 0))) end.
 unfold ArithmeticTypingOffsetParameters.up_parameters,up.
 rewrite source_ren,ArithmeticFusedCapturedPrefix.target_ren,ArithmeticArgumentPruning.unary_rename.
 match goal with |-derives ?J _ => assert (oo:derives J (joined (local (move_setup (fun j=>2+j) s) (move_frame (fun j=>2+j) v))
   (uv kind (up 2 a)) (up 2 A) (Var 1) (Var 0))) end.
 { rewrite <-local_ren;eapply and_left;apply here. }
 pose proof (push 2 b G _ h) as hh;unfold raise in hh;rewrite start_ren in hh.
 destruct kind;[|apply (sort _ (up_parameters 2 O) (move_setup (fun i=>2+i) s) (move_frame (fun i=>2+i) v)
   (up 2 a) (up 2 A) (Var 1) (Var 0));[apply under;exact hh|exact oo]].
 pose proof (push 2 b G _ mo) as mm;unfold raise in mm;rewrite conditions_rename in mm.
 pose proof (push 2 b G _ mc) as cc;unfold raise in cc;rewrite conditions_rename in cc.
 pose proof (push 2 b G _ fund) as ff;unfold raise in ff;rewrite ArithmeticFusedFutureCompactChoice.funded_ren in ff.
 pose proof (push 2 b G _ reserve) as rr;unfold raise in rr;cbn [rename_formula] in rr;rewrite ArithmeticOffsetIdentityBudget.reserve_ren in rr.
 pose proof (push 2 b G _ st) as ss;unfold raise in ss;rewrite stored_ren_for in ss.
 pose proof (push 2 b G _ mem) as me;unfold raise in me;rewrite ArithmeticFusedFutureSourceMemory.memory_ren in me.
 pose proof (push 2 b G _ ty) as tt;unfold raise in tt;rewrite typing_rename,ArithmeticArgumentPruning.unary_rename in tt.
 apply (variable _ (up_parameters 2 O) (move_setup (fun j=>2+j) s) (move_frame (fun j=>2+j) v) (up 2 a) (up 2 A)).
 - change (rn (fun j=>2+j) (bound s)=ArithmeticFusedFutureMapChoice.visible (up 2 (width s)) (up 2 (duration s))).
   rewrite size,ArithmeticFusedFutureMapChoice.visible_ren;reflexivity.
 - apply under;exact mm.
 - apply under;exact cc.
 - apply under;exact ff.
 - apply under;exact rr.
 - apply under;exact hh.
 - apply under;exact ss.
 - apply under;exact me.
 - apply under;exact tt.
 - exact oo.
Defined.

Module MF:=ArithmeticFusedMemoryFamily.ArithmeticFusedMemoryFamily.
Module I:=ArithmeticFusedFutureFamilyInstance.ArithmeticFusedFutureFamilyInstance.
Module Ready:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Local Abbreviation family O s k0 n0 w e Z seed g :=
 (MF.Family (ArithmeticFusedGradedFamily.Family (I.family s k0 n0 w e Z) seed g) O).
Definition leaf_at G O s k0 n0 w e Z seed g a k C kind code A
 (hw:width s=ArithmeticFusedFutureLiftedBudget.width w (duration s))
 (hm:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (mo:derives G (conditions (origin s))) (mc:derives G (conditions O))
 (fund:derives G (funded s)) (reserve:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (common:derives G (I.common s k0 n0))
 (small:derives G (Le (ArithmeticFusedFuturePhysicalChild.source_floor (classifier s)) w))
 (paid:derives G (Le (ArithmeticFusedEnvironmentWidth.limit (bound s)) (price s)))
 (ty:derives G (typing (origin s) k C (uv kind code) A))
 (state:derives G (MF.state (family O s k0 n0 w e Z seed g) a k C))
 (nf:derives G (ArithmeticFusedFutureFrameFamily.normal (I.family s k0 n0 w e Z) k (uv kind code))):
 derives G (MF.result (family O s k0 n0 w e Z seed g) a k C (uv kind code) A).
Proof.
 pose proof (and_left _ _ _ state) as graded.
 pose proof (and_left _ _ _ graded) as frame0.
 eapply (attach G O (I.at_setup s a) (I.at_frame k0 n0 e a k C) _ seed g kind code A);
 [exact hm|exact mo|exact mc|exact fund|exact reserve|
  exact (I.restore _ _ _ _ _ _ _ _ _ _ common frame0)|exact (I.stored _ _ _ _ _ _ _ _ _ _ frame0)|
  exact (and_right _ _ _ state)|exact ty|].
 exact (ArithmeticFusedResidualVariable.leaf_at G s k0 n0 w e Z a k C seed g kind code A
   hw hm mo fund common small paid ty graded nf).
Defined.

Lemma family_ren O s k0 n0 w e Z seed g f:MF.ren f (family O s k0 n0 w e Z seed g)=
 family (rename_parameters f O) (move_setup f s) (rn f k0) (rn f n0) (rn f w) (rn f e) (rn f Z) (rn f seed) (rn f g).
Proof.
 match goal with |- _=?rhs => change (MF.Family (ArithmeticFusedGradedFamily.ren f (ArithmeticFusedGradedFamily.Family (I.family s k0 n0 w e Z) seed g))
   (rename_parameters f O)=rhs) end.
 rewrite ArithmeticFusedResidualVariable.family_ren;reflexivity.
Qed.
Definition leaf G O s k0 n0 w e Z seed g k C kind code A
 (hw:width s=ArithmeticFusedFutureLiftedBudget.width w (duration s))
 (hm:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (mo:derives G (conditions (origin s))) (mc:derives G (conditions O))
 (fund:derives G (funded s)) (reserve:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (common:derives G (I.common s k0 n0))
 (small:derives G (Le (ArithmeticFusedFuturePhysicalChild.source_floor (classifier s)) w))
 (paid:derives G (Le (ArithmeticFusedEnvironmentWidth.limit (bound s)) (price s)))
 (ty:derives G (typing (origin s) k C (uv kind code) A)):
 derives G (MF.spec (family O s k0 n0 w e Z seed g) k C (uv kind code) A).
Proof.
 apply MF.introduce;intros J f mv a bounds state nf.
 rewrite family_ren in state,nf|-*;rewrite ArithmeticArgumentPruning.unary_rename in nf|-*.
 eapply leaf_at.
 - change (rn f (width s)=ArithmeticFusedFutureLiftedBudget.width (rn f w) (rn f (duration s))).
   rewrite hw,ArithmeticFusedFutureLiftedBudget.width_ren;reflexivity.
 - change (rn f (bound s)=ArithmeticFusedFutureMapChoice.visible (rn f (width s)) (rn f (duration s))).
   rewrite hm,ArithmeticFusedFutureMapChoice.visible_ren;reflexivity.
 - pose proof (mv _ mo) as h;rewrite conditions_rename in h;exact h.
 - pose proof (mv _ mc) as h;rewrite conditions_rename in h;exact h.
 - pose proof (mv _ fund) as h;rewrite ArithmeticFusedFutureCompactChoice.funded_ren in h;exact h.
 - pose proof (mv _ reserve) as h;cbn [rename_formula] in h;rewrite ArithmeticOffsetIdentityBudget.reserve_ren in h;exact h.
 - pose proof (mv _ common) as h;rewrite I.common_ren in h;exact h.
 - pose proof (mv _ small) as h;cbn [rename_formula] in h;rewrite ArithmeticFusedFutureFamilyLeaves.floor_ren,class_ren in h;exact h.
 - pose proof (mv _ paid) as h;cbn [rename_formula] in h;rewrite ArithmeticFusedEnvironmentWidth.limit_ren in h;exact h.
 - pose proof (mv _ ty) as h;rewrite typing_rename,ArithmeticArgumentPruning.unary_rename in h;exact h.
 - exact state.
 - exact nf.
Defined.
Definition physical G O s v w Z g kind a A (ready:Ready.ready G s v w Z)
 (mc:derives G (conditions O)) (reserve:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (mem:derives G (memory O s v)) (ty:derives G (typing (origin s) (arity v) (domain v) (uv kind a) A))
 (current:derives G (ArithmeticFusedGradedLookup.state (target s) (ArithmeticFusedGradedFunding.seed s) g (depth v) (context v)))
 (nf:derives G (ArithmeticFusedFutureFrameFamily.normal (I.family s (source_depth v) (target_depth v) w (remaining v) Z)
   (arity v) (uv kind a))):
 derives G (result O s v (ArithmeticFusedEnvironmentWidth.limit (bound s)) (ArithmeticFusedGradedFunding.seed s) g (uv kind a) A).
Proof.
 apply (MF.use_concrete G O s v w Z ready g (uv kind a) A);[|exact current|exact mem|exact nf].
 eapply leaf;[exact (Ready.width_eq ready)|exact (Ready.bound_eq ready)|exact (Ready.facts ready Ready.OriginModel)|
   exact mc|exact (Ready.facts ready Ready.Funding)|exact reserve| |exact (Ready.facts ready Ready.SourceFloor)| |exact ty].
 - eapply (I.fixed G s (source_depth v) (target_depth v) (remaining v) (I.coordinates (physical s) v) (arity v) (domain v)).
   rewrite I.coordinates_setup,I.coordinates_frame by exact (Ready.clock_eq ready);exact (Ready.facts ready Ready.Started).
 - rewrite (Ready.price_eq ready);unfold ArithmeticFusedFuturePhysicalAssembly.credit_limit;ArithmeticFusedZeroSelection.pick.
Defined.
End ArithmeticFusedMemoryLeaf.
Print Assumptions ArithmeticFusedMemoryLeaf.sort.
Print Assumptions ArithmeticFusedMemoryLeaf.variable.
Print Assumptions ArithmeticFusedMemoryLeaf.leaf.
Print Assumptions ArithmeticFusedMemoryLeaf.physical.
