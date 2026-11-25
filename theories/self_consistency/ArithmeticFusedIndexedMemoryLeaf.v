(** Augment each physical leaf at its literal output witnesses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticFusedMemoryLeaf ArithmeticFusedCapturedSlotOriginCapture ArithmeticFusedCapturedSlotOriginReturn ArithmeticFusedIndexedMemoryFamily ArithmeticFusedIndexedMemoryResult StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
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
Module ArithmeticFusedIndexedMemoryLeaf.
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

Definition sort G s v a A u V (h:derives G (start s v))
 (out:derives G (joined (local s v) (uv false a) A u V)):
 derives G (Not (lambda u)).
Proof.
 assert (rr:derives G (ArithmeticFusedFutureLiftedReplay.input (classifier s) (physical s) (K s)
   (bound s) (arity v) (domain v) (depth v) (env v))) by (field h).
 eapply (ArithmeticFusedSpineImages.transfer G (uv false a) u);[|apply ArithmeticTypedSort.not_lambda].
 eapply (ArithmeticHereditaryFunctionLeaves.sort_value _ (ArithmeticFusedBinderAssembly.worker (K s))
   (Succ Zero) (depth v) (env v));[|field (and_left _ _ _ (and_right _ _ _ out))].
 eapply ArithmeticFusedBinderAssembly.functional;field (and_left _ _ _ rr).
Defined.

Definition variable G O s v seed g a A u V
 (size:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (mo:derives G (conditions (origin s))) (mc:derives G (conditions O))
 (fund:derives G (funded s)) (reserve:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (h:derives G (start s v)) (st:derives G (stored_for true s v)) (mem:derives G (memory O s v))
 (current:derives G (ArithmeticFusedGradedLookup.state (target s) seed g (depth v) (context v)))
 (ty:derives G (typing (origin s) (arity v) (domain v) (uv true a) A))
 (out:derives G (joined (local s v) (uv true a) A u V)):
 derives G (ArithmeticFusedIndexedMemoryResult.selective O (source s) (tick v) (local s v) (ArithmeticFusedFutureGuardedFrame.worlds s v) seed g (uv true a) u V).
Proof.
 apply imp_intro,imp_intro.
 eapply (ArithmeticFusedCapturedSlotOriginReturn.fresh _ O s v);[do 2 apply under;exact h|do 2 apply under;exact current|].
 eapply imp_elim;[eapply imp_elim;[|apply under,here]|apply here].
 do 2 apply under;eapply ArithmeticFusedCapturedSlotOriginCapture.variable;eassumption.
Defined.
Local Abbreviation worlds := ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation result O s v := (ArithmeticFusedIndexedMemoryResult.result O (source s) (tick v) (local s v) (worlds s v)).
Local Abbreviation original O s v := (ArithmeticFusedMemoryResult.result O (source s) (tick v) (local s v) (worlds s v)).
Definition attach G O s v b seed g kind a A
 (size:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (mo:derives G (conditions (origin s))) (mc:derives G (conditions O))
 (fund:derives G (funded s)) (reserve:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (h:derives G (start s v)) (st:derives G (stored_for true s v)) (mem:derives G (memory O s v))
 (ty:derives G (typing (origin s) (arity v) (domain v) (uv kind a) A))
 (current:derives G (ArithmeticFusedGradedLookup.state (target s) seed g (depth v) (context v)))
 (out:derives G (original O s v b seed g (uv kind a) A)):
 derives G (result O s v b seed g (uv kind a) A).
Proof.
 unfold ArithmeticFusedIndexedMemoryResult.result,ArithmeticFusedMemoryResult.result in *.
 eapply (ArithmeticBoundedBlockMapping.map_block 2 b);[|exact out].
 apply and_intro;[apply here|].
 pose (f:=fun i:nat=>2+i).
 change (ArithmeticFusedIndexedMemoryResult.E.lift 2 (local s v)) with (ArithmeticFusedFutureWorldEnvironment.ren f (local s v)).
 change (ArithmeticFusedFutureGuardedWorld.up0 2 (worlds s v)) with (ArithmeticFusedFutureGuardedWorld.ren f (worlds s v)).
 change (ArithmeticTypingOffsetParameters.up_parameters 2 (source s)) with (ArithmeticTypingOffsetParameters.rename_parameters f (source s)).
 rewrite local_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren,source_ren.
 change (up 2 (uv kind a)) with (rn f (uv kind a));rewrite ArithmeticArgumentPruning.unary_rename.
 match goal with |-derives ?J _ => assert (oo:derives J (joined (local (move_setup (fun j=>2+j) s) (move_frame (fun j=>2+j) v))
   (uv kind (up 2 a)) (up 2 A) (Var 1) (Var 0))) end.
 { rewrite <-local_ren.
   match goal with |-derives (?p::?H) _=>pose proof (and_left _ _ _ (and_left _ _ _ (here H p))) as j end.
   change (up 2 (uv kind a)) with (rn f (uv kind a)) in j;rewrite ArithmeticArgumentPruning.unary_rename in j;exact j. }
 pose proof (push 2 b G _ h) as hh;unfold raise in hh;rewrite start_ren in hh.
 destruct kind;[|apply imp_intro,imp_intro,false_elim;eapply imp_elim;[do 2 apply under;apply (sort _ (move_setup f s) (move_frame f v) (up 2 a) (up 2 A) (Var 1) (Var 0));[apply under;exact hh|exact oo]|apply here]].
 pose proof (push 2 b G _ current) as cur;unfold raise in cur;rewrite ArithmeticFusedGradedLookup.state_ren,target_ren in cur.
 pose proof (push 2 b G _ mo) as mm;unfold raise in mm;rewrite conditions_rename in mm.
 pose proof (push 2 b G _ mc) as cc;unfold raise in cc;rewrite conditions_rename in cc.
 pose proof (push 2 b G _ fund) as ff;unfold raise in ff;rewrite ArithmeticFusedFutureCompactChoice.funded_ren in ff.
 pose proof (push 2 b G _ reserve) as rr;unfold raise in rr;cbn [rename_formula] in rr;rewrite ArithmeticOffsetIdentityBudget.reserve_ren in rr.
 pose proof (push 2 b G _ st) as ss;unfold raise in ss;rewrite stored_ren_for in ss.
 pose proof (push 2 b G _ mem) as me;unfold raise in me;rewrite ArithmeticFusedFutureSourceMemory.memory_ren in me.
 pose proof (push 2 b G _ ty) as tt;unfold raise in tt;rewrite typing_rename,ArithmeticArgumentPruning.unary_rename in tt.
 apply (variable _ (up_parameters 2 O) (move_setup (fun j=>2+j) s) (move_frame (fun j=>2+j) v) (up 2 seed) (up 2 g) (up 2 a) (up 2 A)).
 - change (rn (fun j=>2+j) (bound s)=ArithmeticFusedFutureMapChoice.visible (up 2 (width s)) (up 2 (duration s))).
   rewrite size,ArithmeticFusedFutureMapChoice.visible_ren;reflexivity.
 - apply under;exact mm.
 - apply under;exact cc.
 - apply under;exact ff.
 - apply under;exact rr.
 - apply under;exact hh.
 - apply under;exact ss.
 - apply under;exact me.
 - apply under;exact cur.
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
 derives G (ArithmeticFusedIndexedMemoryFamily.result (family O s k0 n0 w e Z seed g) a k C (uv kind code) A).
Proof.
 pose proof (and_left _ _ _ state) as graded.
 pose proof (and_left _ _ _ graded) as frame0.
 eapply (attach G O (I.at_setup s a) (I.at_frame k0 n0 e a k C) _ seed g kind code A);
 [exact hm|exact mo|exact mc|exact fund|exact reserve|
  exact (I.restore _ _ _ _ _ _ _ _ _ _ common frame0)|exact (I.stored _ _ _ _ _ _ _ _ _ _ frame0)|
  exact (and_right _ _ _ state)|exact ty|exact (and_right _ _ _ graded)|].
 exact (ArithmeticFusedMemoryLeaf.leaf_at G O s k0 n0 w e Z seed g a k C kind code A
  hw hm mo mc fund reserve common small paid ty state nf).
Defined.
Definition leaf G O s k0 n0 w e Z seed g k C kind code A
 (hw:width s=ArithmeticFusedFutureLiftedBudget.width w (duration s))
 (hm:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (mo:derives G (conditions (origin s))) (mc:derives G (conditions O))
 (fund:derives G (funded s)) (reserve:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (common:derives G (I.common s k0 n0))
 (small:derives G (Le (ArithmeticFusedFuturePhysicalChild.source_floor (classifier s)) w))
 (paid:derives G (Le (ArithmeticFusedEnvironmentWidth.limit (bound s)) (price s)))
 (ty:derives G (typing (origin s) k C (uv kind code) A)):
 derives G (ArithmeticFusedIndexedMemoryFamily.spec (family O s k0 n0 w e Z seed g) k C (uv kind code) A).
Proof.
 apply ArithmeticFusedIndexedMemoryFamily.introduce;intros J f mv a bounds state nf.
 rewrite ArithmeticFusedMemoryLeaf.family_ren in state,nf|-*;rewrite ArithmeticArgumentPruning.unary_rename in nf|-*.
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
End ArithmeticFusedIndexedMemoryLeaf.
Print Assumptions ArithmeticFusedIndexedMemoryLeaf.leaf.
