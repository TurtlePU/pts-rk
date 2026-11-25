(** Source lookup returns the actual joined replacement. Its stored row
    distinguishes an image from the protected base and a retained variable. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticArgumentPruning ArithmeticCallArguments
 ArithmeticFactTransport ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticJointApplicationBounds ArithmeticFusedFutureFrameEntries
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedLeaves ArithmeticFusedFutureFrameEntry ArithmeticFusedFutureAnchor
 ArithmeticFusedFutureGuardedEntries ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureWorldEnvironment
 ArithmeticFusedFutureGuardedResult ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureLeaves ArithmeticFusedInsertionPaths
 ArithmeticFusedGradedLeaves ArithmeticFusedGradedResult ArithmeticFusedResidualResult ArithmeticFusedResidualObservation ArithmeticFusedFixedPaths
 ArithmeticFusedLookupRecovery ArithmeticFusedGradedLookup ArithmeticFusedGradedFamily ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetOrigin ArithmeticRetainedTypingSupport ArithmeticFusedFutureFamilyLeaves ArithmeticFusedFuturePhysicalChild
 ArithmeticFusedFutureFamilyInstance ArithmeticFusedFutureFrameFamily ArithmeticFusedFutureSourceNormality
 ArithmeticFusedFutureTypingDepth ArithmeticFusedFutureMapChoice ArithmeticFusedFutureLiftedBudget ArithmeticFusedFutureCompactChoice
 ArithmeticFusedEnvironmentWidth ArithmeticTypingLeafSteps ArithmeticCheckerProgram ArithmeticCheckerFacts.
Module ArithmeticFusedResidualVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module GF:=ArithmeticFusedGradedFamily.ArithmeticFusedGradedFamily.
Module R:=ArithmeticFusedResidualResult.ArithmeticFusedResidualResult.
Module V:=ArithmeticFusedResidualObservation.ArithmeticFusedResidualObservation.
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation joined:=ArithmeticFusedFutureComputedEntry.joined.
Local Abbreviation var a:=(unary TVar a).
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation rn:=rename_term.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let P:=constr:(and_right _ _ _ H) in field P].

Definition move_root G Q seed g n D u B n' u' B'
 (en:derives G (Eq n n')) (eu:derives G (Eq u u')) (eb:derives G (Eq B B'))
 (valid:derives G (V.validity Q seed g (node Zero n D u B))):
 derives G (V.validity Q seed g (node Zero n' D u' B')).
Proof.
 pose proof (eq_subst G (node Zero n D u B) (node Zero n' D u' B')
    (V.validity (W.ren S Q) (shift_term seed) (shift_term g) (Var 0))) as change_root.
 unfold inst in change_root;rewrite !V.validity_sub,!ArithmeticFusedFutureGuardedFrame.parameters_inst,!instantiate_shift_term in change_root.
 apply change_root;[|exact valid].
 unfold node;apply ArithmeticCallArguments.tuple_equal;[reflexivity|].
 intros [|[|[|[|[|j]]]]] hj;cbn [nth];try (exfalso;cbn in hj;lia);first [apply eq_reflexivity|assumption].
Defined.

Definition stored_at G s v seed g i A u B (h:derives G (start s v))
 (lookups:derives G (ArithmeticFusedLookupRecovery.lookups (target s) (context v)))
 (sc:derives G (ArithmeticTypingOffsetOrigin.type_scope (target s) (depth v) u))
 (r:derives G (ArithmeticFusedFutureGuardedFrame.row s v i A u B)):
 derives G (V.validity (worlds s v) seed g (node Zero (depth v) (context v) u B)).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ h)))) as frame0.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ frame0)))) as prefix.
 assert (hu:derives G (ArithmeticTypedEnvironmentSyntax.get (physical s) (env v) i u)) by (field r).
 assert (hb:derives G (replaced (physical s) (Succ Zero) (depth v) (env v) A B)) by (field r).
 pose proof (ArithmeticFusedFutureFrameEntry.support_start G (origin s) (physical s) (worker s) (tables s)
  (original_ctx s) (original_target s) (width s) (bound s) (price s) (duration s)
  (tick v) (cost v) (clock v) (source_depth v) (target_depth v) (passed v) (arity v) (domain v) (depth v) (context v) (remaining v)
  (and_left _ _ _ h) frame0 ltac:(field h) ltac:(field h) ltac:(field h) u B
  (ArithmeticJointApplicationBounds.worker_field _ (physical s) ArithmeticHereditaryProgram.EnvGet [env v;i;u] 2 hu)
  (ArithmeticJointApplicationBounds.worker_field _ (physical s) ArithmeticHereditaryProgram.Replace [Succ Zero;depth v;env v;A;B] 4 hb)) as ready.
 assert (support:derives G (ArithmeticRetainedTypingSupport.support (target s) (storage v) (target_depth v)
   (original_target s) (passed v) (depth v) (context v) u B)) by (field r).
 pose proof (ArithmeticFusedFutureAnchor.construct _ _ _ _ _ _ _ _ (and_left _ _ _ ready)) as anchor.
 eapply or_elim;[exact support| |].
 - eapply (move_root _ (worlds s v) seed g (Add (target_depth v) (passed v)) (context v) u B);[apply symmetry,under;field prefix|apply eq_reflexivity|apply eq_reflexivity|].
   eapply (ArithmeticFusedFixedPaths.valid _ (target s) (target_depth v) (original_target s) (passed v) (context v) (remaining v) (ArithmeticFusedEnvironmentWidth.limit (bound s)) seed g u B);[apply under;exact anchor|apply here].
 - apply V.restrict; eapply (ArithmeticFusedGradedLeaves.retained_variable _ (worlds s v) seed g _ _ _ _ (storage v));
   [apply under;field (and_left _ _ _ ready)|apply under;exact sc|apply under;exact lookups|apply here].
Defined.

Definition variable_at G s v seed g a i A u B x X (h:derives G (start s v))
 (lookups:derives G (ArithmeticFusedLookupRecovery.lookups (target s) (context v)))
 (num:derives G (fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) Natural [a;i]))
 (bi:derives G (Le (Succ i) (arity v))) (lk:derives G (lookup (classifier s) (domain v) i A))
 (r:derives G (ArithmeticFusedFutureGuardedFrame.point s v i A x X))
 (out:derives G (joined (local s v) (var a) A u B)):
 derives G (V.validity (worlds s v) seed g (node Zero (depth v) (context v) u B)).
Proof.
 pose proof (ArithmeticFusedFutureGuardedLeaves.variable_values G s v a i A u B x X h num bi lk r out) as same.
 assert (sc:derives G (ArithmeticTypingOffsetOrigin.type_scope (target s) (depth v) x)).
 { eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ out)))].
   split;[apply eq_reflexivity|split;[apply symmetry;exact (and_left _ _ _ same)|exact tt]]. }
 eapply (move_root _ (worlds s v) seed g (depth v) (context v) x X);[apply eq_reflexivity|exact (and_left _ _ _ same)|exact (and_right _ _ _ same)|].
 exact (stored_at G s v seed g i A x X h lookups sc (and_left _ _ _ r)).
Defined.

Definition stored_variable G s v seed g a i A u B (h:derives G (start s v)) (stored:derives G (stored_for true s v))
 (lookups:derives G (ArithmeticFusedLookupRecovery.lookups (target s) (context v)))
 (num:derives G (fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) Natural [a;i]))
 (bi:derives G (Le (Succ i) (arity v))) (lk:derives G (lookup (classifier s) (domain v) i A))
 (out:derives G (joined (local s v) (var a) A u B)):
 derives G (V.validity (worlds s v) seed g (node Zero (depth v) (context v) u B)).
Proof.
 pose proof (push 2 (storage v) G _ h) as hh;unfold raise in hh;rewrite start_ren in hh.
 pose proof (push 2 (storage v) G _ lookups) as ll;unfold raise in ll;rewrite ArithmeticFusedLookupRecovery.lookups_ren,target_ren in ll.
 pose proof (push 2 (storage v) G _ num) as nn;unfold raise in nn;rewrite fact_rename in nn.
 pose proof (push 2 (storage v) G _ bi) as bb.
 pose proof (push 2 (storage v) G _ lk) as loc;unfold raise in loc;rewrite lookup_rename,class_ren in loc.
 pose proof (push 2 (storage v) G _ out) as oo;unfold raise in oo;rewrite ArithmeticFusedFutureComputedEntry.joined_ren,local_ren,ArithmeticArgumentPruning.unary_rename in oo.
 eapply (eliminate 2 (storage v));[|exact (ArithmeticFusedFutureGuardedFrame.construct _ _ _ _ _ h stored bi lk)].
 unfold raise;rewrite V.validity_ren,ArithmeticFusedInsertionPaths.node_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren.
 eapply (variable_at _ (move_setup (fun j=>2+j) s) (move_frame (fun j=>2+j) v)
  (up 2 seed) (up 2 g) (up 2 a) (up 2 i) (up 2 A) (up 2 u) (up 2 B) (Var 1) (Var 0));
 [apply under;exact hh|apply under;exact ll|rewrite <-class_ren;apply under;exact nn|
  apply under;exact bb|apply under;exact loc|apply here|apply under;exact oo].
Defined.

Definition variable_point G s v seed g a A u B (h:derives G (start s v)) (stored:derives G (stored_for true s v))
 (lookups:derives G (ArithmeticFusedLookupRecovery.lookups (target s) (context v)))
 (ty:derives G (typing (classifier s) (arity v) (domain v) (var a) A))
 (out:derives G (joined (local s v) (var a) A u B)):
 derives G (R.point (local s v) (worlds s v) seed g (var a) A u B).
Proof.
 apply and_intro;[exact out|apply and_intro;[exact (ArithmeticFusedGradedLeaves.node_bound _ _ _ _ _ _ _ h out)|]].
 eapply (ArithmeticFusedFutureLeaves.read _ true (classifier s) (arity v) (domain v) a A);[field h|exact ty|].
 intros J f mv i num info.
 pose proof (mv _ h) as hh;rewrite start_ren in hh.
 pose proof (mv _ stored) as ss;rewrite stored_ren_for in ss.
 pose proof (mv _ lookups) as ll;rewrite ArithmeticFusedLookupRecovery.lookups_ren,target_ren in ll.
 pose proof (mv _ out) as pair;rewrite ArithmeticFusedFutureComputedEntry.joined_ren,local_ren,ArithmeticArgumentPruning.unary_rename in pair.
 unfold ArithmeticFusedGradedResult.root;rewrite V.validity_ren,ArithmeticFusedInsertionPaths.node_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren.
 rewrite class_ren in info;eapply (stored_variable _ (move_setup f s) (move_frame f v) (rn f seed) (rn f g) (rn f a) i (rn f A));
 [exact hh|exact ss|exact ll|rewrite <-class_ren;exact num|field info|field info|exact pair].
Defined.

Definition upgrade_variable G s v seed g a A b (h:derives G (start s v)) (stored:derives G (stored_for true s v))
 (lookups:derives G (ArithmeticFusedLookupRecovery.lookups (target s) (context v)))
 (ty:derives G (typing (classifier s) (arity v) (domain v) (var a) A))
 (out:derives G (ArithmeticFusedFutureGuardedResult.result (local s v) (worlds s v) b (var a) A)):
 derives G (R.result (local s v) (worlds s v) b seed g (var a) A).
Proof.
 pose proof (push 2 b G _ h) as hh;unfold raise in hh;rewrite start_ren in hh.
 pose proof (push 2 b G _ stored) as ss;unfold raise in ss;rewrite stored_ren_for in ss.
 pose proof (push 2 b G _ lookups) as ll;unfold raise in ll;rewrite ArithmeticFusedLookupRecovery.lookups_ren,target_ren in ll.
 pose proof (push 2 b G _ ty) as tt;unfold raise in tt;rewrite typing_rename,class_ren,ArithmeticArgumentPruning.unary_rename in tt.
 unfold R.result,ArithmeticFusedFutureGuardedResult.result in *.
 eapply (ArithmeticBoundedBlockMapping.map_block 2 b);[|exact out].
 change (ArithmeticFusedFutureWorldEnvironment.lift 2 (local s v)) with (ArithmeticFusedFutureWorldEnvironment.ren (fun j=>2+j) (local s v)) in *.
 change (W.up0 2 (worlds s v)) with (W.ren (fun j=>2+j) (worlds s v)).
 change (up 2 (var a)) with (rename_term (fun j=>2+j) (var a)) in *.
 rewrite local_ren,ArithmeticArgumentPruning.unary_rename,ArithmeticFusedFutureGuardedFrame.worlds_ren.
 apply (variable_point _ (move_setup (fun j=>2+j) s) (move_frame (fun j=>2+j) v) (up 2 seed) (up 2 g) (up 2 a) (up 2 A) (Var 1) (Var 0));
 [apply under;exact hh|apply under;exact ss|apply under;exact ll|apply under;exact tt|eapply and_left;apply here].
Defined.

Local Abbreviation family s k0 n0 w e Z seed g:=(GF.Family (ArithmeticFusedFutureFamilyInstance.family s k0 n0 w e Z) seed g).
Definition leaf_at G s k0 n0 w e Z a k C seed g kind code A
 (hw:width s=ArithmeticFusedFutureLiftedBudget.width w (duration s))
 (hm:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (mo:derives G (conditions (origin s)))
 (fund:derives G (ArithmeticFusedFutureCompactChoice.funded (maps s) (worker s) (width s) (duration s)))
 (common:derives G (ArithmeticFusedFutureFamilyInstance.common s k0 n0))
 (small:derives G (Le (ArithmeticFusedFuturePhysicalChild.source_floor (classifier s)) w))
 (paid:derives G (Le (ArithmeticFusedEnvironmentWidth.limit (bound s)) (price s)))
 (ty:derives G (typing (origin s) k C (unary (ArithmeticTypingLeafSteps.tag kind) code) A))
 (state:derives G (GF.state (family s k0 n0 w e Z seed g) a k C))
 (nf:derives G (ArithmeticFusedFutureFrameFamily.normal (ArithmeticFusedFutureFamilyInstance.family s k0 n0 w e Z)
   k (unary (ArithmeticTypingLeafSteps.tag kind) code))):
 derives G (GF.result (family s k0 n0 w e Z seed g) a k C (unary (ArithmeticTypingLeafSteps.tag kind) code) A).
Proof.
 pose proof (and_left _ _ _ state) as frame0.
 destruct kind.
 - pose proof (ArithmeticFusedFutureFamilyInstance.restore _ _ _ _ _ _ _ _ _ _ common frame0) as ready.
   pose (s1:=ArithmeticFusedFutureFamilyInstance.at_setup s a).
   pose (v1:=ArithmeticFusedFutureFamilyInstance.at_frame k0 n0 e a k C).
   pose proof (ArithmeticFusedFutureSourceNormality.original G s1 v1 _ _ mo ready ty) as reserved.
   pose proof (ArithmeticFusedFutureTypingDepth.original_fact _ _ _ _ _ ready reserved) as typed.
   pose proof (ArithmeticFusedFutureFamilyLeaves.leaf_at G s k0 n0 w e Z a k C true code A hw hm mo fund common small paid ty frame0 nf) as old.
   rewrite ArithmeticFusedFutureFamilyInstance.same_result in old.
   exact (upgrade_variable G s1 v1 seed g code A _ ready
     (ArithmeticFusedFutureFamilyInstance.stored _ _ _ _ _ _ _ _ _ _ frame0)
     (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ state))) typed old).
 - exact (R.restrict _ _ _ _ seed g _ _ (ArithmeticFusedGradedLeaves.sort_at_frame G s k0 n0 w e Z a k C
     seed g code A hw hm mo fund common small paid ty frame0 nf)).
Defined.

Lemma family_ren s k0 n0 w e Z seed g f:GF.ren f (family s k0 n0 w e Z seed g)=
 family (move_setup f s) (rn f k0) (rn f n0) (rn f w) (rn f e) (rn f Z) (rn f seed) (rn f g).
Proof. change (GF.Family (ArithmeticFusedFutureFrameFamily.ren f (ArithmeticFusedFutureFamilyInstance.family s k0 n0 w e Z)) (rn f seed) (rn f g) = family (move_setup f s) (rn f k0) (rn f n0) (rn f w) (rn f e) (rn f Z) (rn f seed) (rn f g)).
 rewrite ArithmeticFusedFutureFamilyInstance.family_ren;reflexivity. Qed.

Definition leaf G s k0 n0 w e Z seed g k C kind code A
 (hw:width s=ArithmeticFusedFutureLiftedBudget.width w (duration s))
 (hm:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (mo:derives G (conditions (origin s)))
 (fund:derives G (ArithmeticFusedFutureCompactChoice.funded (maps s) (worker s) (width s) (duration s)))
 (common:derives G (ArithmeticFusedFutureFamilyInstance.common s k0 n0))
 (small:derives G (Le (ArithmeticFusedFuturePhysicalChild.source_floor (classifier s)) w))
 (paid:derives G (Le (ArithmeticFusedEnvironmentWidth.limit (bound s)) (price s)))
 (ty:derives G (typing (origin s) k C (unary (ArithmeticTypingLeafSteps.tag kind) code) A)):
 derives G (GF.spec (family s k0 n0 w e Z seed g) k C (unary (ArithmeticTypingLeafSteps.tag kind) code) A).
Proof.
 apply GF.introduce;intros J f mv a bounds state nf.
 rewrite family_ren in state,nf|-*;rewrite ArithmeticArgumentPruning.unary_rename in nf|-*.
 eapply leaf_at.
 - change (rn f (width s)=ArithmeticFusedFutureLiftedBudget.width (rn f w) (rn f (duration s))).
   rewrite hw,ArithmeticFusedFutureLiftedBudget.width_ren;reflexivity.
 - change (rn f (bound s)=ArithmeticFusedFutureMapChoice.visible (rn f (width s)) (rn f (duration s))).
   rewrite hm,ArithmeticFusedFutureMapChoice.visible_ren;reflexivity.
 - pose proof (mv _ mo) as h;rewrite conditions_rename in h;exact h.
 - pose proof (mv _ fund) as h;rewrite ArithmeticFusedFutureCompactChoice.funded_ren in h;exact h.
 - pose proof (mv _ common) as h;rewrite ArithmeticFusedFutureFamilyInstance.common_ren in h;exact h.
 - pose proof (mv _ small) as h;cbn [rename_formula] in h;rewrite ArithmeticFusedFutureFamilyLeaves.floor_ren,class_ren in h;exact h.
 - pose proof (mv _ paid) as h;cbn [rename_formula] in h;rewrite ArithmeticFusedEnvironmentWidth.limit_ren in h;exact h.
 - pose proof (mv _ ty) as h;rewrite typing_rename,ArithmeticArgumentPruning.unary_rename in h;exact h.
 - exact state.
 - exact nf.
Defined.
End ArithmeticFusedResidualVariable.
Print Assumptions ArithmeticFusedResidualVariable.stored_at.
Print Assumptions ArithmeticFusedResidualVariable.leaf.
