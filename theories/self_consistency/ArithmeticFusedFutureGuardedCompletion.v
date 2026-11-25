(** Complete the actual output certificate from guarded typing.  Its
    ordinary-prefix field is derived, not a second recursive obligation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax ArithmeticHereditaryNormalSetup
 ArithmeticWorkerConstructionSetup ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureWorldEnvironment
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedLeaves
 ArithmeticFusedFutureGuardedPrefixes ArithmeticFusedFutureGuardedResult ArithmeticFusedFutureComputedEntry
 ArithmeticFusedFuturePhysicalGuard ArithmeticFusedFuturePhysicalAssembly ArithmeticFusedFutureMapChoice
 ArithmeticFusedFutureRankOne ArithmeticFusedFutureRankOneResult ArithmeticFusedEnvironmentWidth
 ArithmeticFusedFutureBinderChoice ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticFormulaActions ArithmeticFusedFutureGuardedOutputs ArithmeticHereditaryNaturalitySetup
 ArithmeticFusedZeroSelection ArithmeticBinaryConstructors ArithmeticPolynomialWorkerScope ArithmeticFusedDomainQuotation
 ArithmeticCheckerProgram ArithmeticArgumentPruning ArithmeticSupportedLiftResult ArithmeticLiftedEnvironmentSyntax.
Module ArithmeticFusedFutureGuardedCompletion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation Ftarget:=ArithmeticFusedFutureWorldEnvironment.target.
Local Abbreviation Fsource:=ArithmeticFusedFutureWorldEnvironment.source.
Local Abbreviation Fprefix:=ArithmeticFusedFutureWorldEnvironment.prefixes.
Local Abbreviation output s v t A u V:=(ArithmeticTypedReplacementSyntax.point (classifier s) (interpretation s)
 (worker_bound (interpretation s)) (worker_table (interpretation s)) (Succ Zero) (arity v) (domain v)
 (depth v) (context v) (env v) t A u V).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Definition ready G s v
 (priced:price s=ArithmeticFusedFuturePhysicalAssembly.credit_limit (bound s))
 (visible:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (h:derives G (start s v)):
 derives G (ArithmeticFusedFutureGuardedPrefixes.ready (worlds s v) (depth v) (context v)).
Proof.
 assert (hp:derives G (ArithmeticTypingOffsetSetup.conditions (target s))) by
  (field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ h))))).
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ h)))) as joint.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ joint)))) as prefix.
 unfold ArithmeticFusedFutureGuardedPrefixes.ready;apply and_intro;[exact hp|].
 apply and_intro;[change (derives G (Le (remaining v) (duration s)));eapply transitive;[apply ArithmeticDigitBounds.extend_left|field h]|].
 apply and_intro;[eapply right_equality;[apply symmetry;field prefix|apply ArithmeticAdditionCancellation.extend_right]|].
 apply and_intro;[|exact (ArithmeticFusedFutureGuardedLeaves.context_scope _ _ _ h)].
 unfold worlds,ArithmeticFusedFutureGuardedFrame.worlds,target in *.
 rewrite priced,visible in hp |- *.
 exact (ArithmeticFusedFuturePhysicalGuard.funded G (origin s) (worker s) (tables s) (original_ctx s) (original_target s)
  (width s) (duration s) (remaining v) (target_depth v) hp).
Defined.
Definition point G s v N B t A u V
 (priced:price s=ArithmeticFusedFuturePhysicalAssembly.credit_limit (bound s))
 (visible:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (h:derives G (start s v))
 (resources:derives G (ArithmeticFusedFutureComputedEntry.resources (local s v) N B t A))
 (allocated:derives G (ArithmeticFusedFutureComputedEntry.allocation (local s v) N))
 (env_scope:derives G (scoped (interpretation s) (depth v) (arity v) (env v)))
 (computed:derives G (output s v t A u V))
 (guarded:derives G (ArithmeticFusedFutureGuardedWorld.all (worlds s v) (depth v) (context v) u V)):
 derives G (ArithmeticFusedFutureGuardedResult.point (local s v) (worlds s v) t A u V).
Proof.
 pose proof (ArithmeticFusedFutureComputedEntry.inputs_base _ (local s v) N B t A resources) as scope.
 assert (f:derives G (ArithmeticFusedFutureRankOne.fixed N (maps s) (Fprefix (local s v)) (classifier s)
  (ArithmeticWorkerConstructionSetup.source (worker s)) (interpretation s) (bound s) B (arity v) (depth v) t A)) by (field resources).
 pose proof (ArithmeticFusedFutureComputedEntry.recover_base _ (local s v) N B t A t u resources allocated env_scope
  ltac:(field f) (and_left _ _ _ scope) ltac:(field computed)) as subject.
 pose proof (ArithmeticFusedFutureComputedEntry.recover_base _ (local s v) N B t A A V resources allocated env_scope
  ltac:(field f) (and_right _ _ _ scope) ltac:(field computed)) as classifier.
 apply and_intro;[|exact guarded].
 unfold ArithmeticFusedFutureComputedEntry.joined;apply and_intro;[exact computed|].
 apply and_intro;[exact subject|apply and_intro;[exact classifier|]].
 exact (ArithmeticFusedFutureGuardedPrefixes.ordinary _ (worlds s v) (insertion v) (depth v) (context v) u V
  (ready _ _ _ priced visible h) guarded).
Defined.
Definition result G s v N B t A u V
 (priced:price s=ArithmeticFusedFuturePhysicalAssembly.credit_limit (bound s))
 (visible:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (h:derives G (start s v))
 (resources:derives G (ArithmeticFusedFutureComputedEntry.resources (local s v) N B t A))
 (allocated:derives G (ArithmeticFusedFutureComputedEntry.allocation (local s v) N))
 (bounds:derives G (ArithmeticFusedFutureRankOneResult.ready (classifier s) (interpretation s) (bound s)
  (arity v) (domain v) (depth v) (env v) t A))
 (computed:derives G (output s v t A u V))
 (guarded:derives G (ArithmeticFusedFutureGuardedWorld.all (worlds s v) (depth v) (context v) u V)):
 derives G (ArithmeticFusedFutureGuardedResult.result (local s v) (worlds s v)
  (ArithmeticFusedEnvironmentWidth.limit (bound s)) t A).
Proof.
 pose proof (ArithmeticFusedFutureRankOneResult.bounds _ _ _ _ _ _ _ _ _ _ _ _ _ bounds computed) as small.
 eapply ArithmeticFusedFutureGuardedResult.introduce;
 [exact (and_left _ _ _ small)|exact (and_right _ _ _ small)|].
 exact (point _ _ _ _ _ _ _ _ _ priced visible h resources allocated ltac:(field bounds) computed guarded).
Defined.
Lemma credit_ren m f:rename_term f (ArithmeticFusedFuturePhysicalAssembly.credit_limit m)=
 ArithmeticFusedFuturePhysicalAssembly.credit_limit (rename_term f m).
Proof.
 unfold ArithmeticFusedFuturePhysicalAssembly.credit_limit;
 cbn [ArithmeticFusedZeroSelection.sum fold_right rename_term].
 rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticPolynomialWorkerScope.capacity_rename,
  ArithmeticFusedDomainQuotation.capacity_rename,!ArithmeticFusedEnvironmentWidth.limit_ren;reflexivity.
Qed.
Definition from_computed G s v N B L t A
 (priced:price s=ArithmeticFusedFuturePhysicalAssembly.credit_limit (bound s))
 (visible:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (h:derives G (start s v))
 (resources:derives G (ArithmeticFusedFutureComputedEntry.resources (local s v) N B t A))
 (allocated:derives G (ArithmeticFusedFutureComputedEntry.allocation (local s v) N))
 (env_scope:derives G (scoped (interpretation s) (depth v) (arity v) (env v)))
 (computed:derives G (ArithmeticFusedFutureGuardedOutputs.computed (local s v) L t A))
 (guarded:forall J f,(forall X,derives G X->derives J (rename_formula f X))->forall u V,
  derives J (ArithmeticFusedFutureGuardedOutputs.output (ArithmeticFusedFutureWorldEnvironment.ren f (local s v))
   (rename_term f t) (rename_term f A) u V)->
  derives J (ArithmeticFusedFutureGuardedWorld.all (ArithmeticFusedFutureGuardedWorld.ren f (worlds s v))
   (rename_term f (depth v)) (rename_term f (context v)) u V)):
 derives G (ArithmeticFusedFutureGuardedResult.result (local s v) (worlds s v) L t A).
Proof.
 eapply ArithmeticFusedFutureGuardedOutputs.lift_computed;[exact computed|].
 intros J f move u V out.
 pose proof (guarded J f move u V out) as future.
 pose proof (move _ h) as hh;rewrite start_ren in hh.
 pose proof (move _ resources) as rr;rewrite ArithmeticFusedFutureComputedEntry.resources_ren,local_ren in rr.
 pose proof (move _ allocated) as aa;rewrite ArithmeticFusedFutureComputedEntry.allocation_ren,local_ren in aa.
 pose proof (move _ env_scope) as ee;rewrite scoped_rename,interp_ren in ee.
 rewrite local_ren in out|-*.
 rewrite ArithmeticFusedFutureGuardedFrame.worlds_ren in future|-*.
 eapply point;[| |exact hh|exact rr|exact aa|exact ee|exact out|exact future].
 - change (rename_term f (price s)=ArithmeticFusedFuturePhysicalAssembly.credit_limit (rename_term f (bound s))).
   rewrite priced,credit_ren;reflexivity.
 - change (rename_term f (bound s)=ArithmeticFusedFutureMapChoice.visible (rename_term f (width s)) (rename_term f (duration s))).
   rewrite visible,ArithmeticFusedFutureMapChoice.visible_ren;reflexivity.
Defined.
Definition target_model G s v (h:derives G (start s v)):derives G (conditions (interpretation s)).
Proof. field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ h)))). Defined.
Section Constructors.
Variables (G:list formula) (s:setup) (v:frame) (N:ArithmeticHereditaryNaturalitySetup.parameters) (B L:term).
Hypotheses
 (priced:price s=ArithmeticFusedFuturePhysicalAssembly.credit_limit (bound s))
 (visible:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (h:derives G (start s v))
 (allocated:derives G (ArithmeticFusedFutureComputedEntry.allocation (local s v) N))
 (env_scope:derives G (scoped (interpretation s) (depth v) (arity v) (env v))).
Local Abbreviation J:=(interpretation s).
Local Abbreviation one:=(Succ Zero).
Local Abbreviation wall:=ArithmeticFusedFutureGuardedWorld.all.
Local Abbreviation computed:=(ArithmeticFusedFutureGuardedOutputs.computed (local s v) L).
Definition product A b Y Z H0 g
 (resources:derives G (ArithmeticFusedFutureComputedEntry.resources (local s v) N B (binary TPi A b) (unary TSort g)))
 (domain:derives G (replaced J one (depth v) (env v) A Y))
 (shift:derives G (ArithmeticSupportedLiftResult.shifted J (env v) H0))
 (body:derives G (replaced J one (Succ (depth v)) (ArithmeticLiftedEnvironmentSyntax.lifted H0) b Z))
 (out:derives G (computed (binary TPi A b) (unary TSort g)))
 (guarded:derives G (wall (worlds s v) (depth v) (context v) (binary TPi Y Z) (unary TSort g))):
 derives G (ArithmeticFusedFutureGuardedResult.result (local s v) (worlds s v) L (binary TPi A b) (unary TSort g)).
Proof.
 eapply from_computed;[exact priced|exact visible|exact h|exact resources|exact allocated|exact env_scope|exact out|].
 intros K f move u V raw.
 pose proof (move _ (target_model _ _ _ h)) as model;rewrite conditions_rename in model.
 pose proof (move _ domain) as da;rewrite replaced_rename in da.
 pose proof (move _ shift) as sh;rewrite ArithmeticSupportedLiftResult.shifted_rename in sh.
 pose proof (move _ body) as db;rewrite replaced_rename,ArithmeticLiftedEnvironmentSyntax.lifted_rename in db.
 pose proof (move _ guarded) as future;rewrite ArithmeticFusedFutureGuardedWorld.all_ren,
  ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in future.
 rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in raw.
 eapply ArithmeticFusedFutureGuardedOutputs.product;[exact model|exact da|exact sh|exact db|exact raw|exact future].
Defined.
Definition abstraction A b t Y Z U H0
 (resources:derives G (ArithmeticFusedFutureComputedEntry.resources (local s v) N B (binary TLam A t) (binary TPi A b)))
 (domain:derives G (replaced J one (depth v) (env v) A Y))
 (shift:derives G (ArithmeticSupportedLiftResult.shifted J (env v) H0))
 (codomain:derives G (replaced J one (Succ (depth v)) (ArithmeticLiftedEnvironmentSyntax.lifted H0) b Z))
 (body:derives G (replaced J one (Succ (depth v)) (ArithmeticLiftedEnvironmentSyntax.lifted H0) t U))
 (out:derives G (computed (binary TLam A t) (binary TPi A b)))
 (guarded:derives G (wall (worlds s v) (depth v) (context v) (binary TLam Y U) (binary TPi Y Z))):
 derives G (ArithmeticFusedFutureGuardedResult.result (local s v) (worlds s v) L (binary TLam A t) (binary TPi A b)).
Proof.
 eapply from_computed;[exact priced|exact visible|exact h|exact resources|exact allocated|exact env_scope|exact out|].
 intros K f move u V raw.
 pose proof (move _ (target_model _ _ _ h)) as model;rewrite conditions_rename in model.
 pose proof (move _ domain) as da;rewrite replaced_rename in da.
 pose proof (move _ shift) as sh;rewrite ArithmeticSupportedLiftResult.shifted_rename in sh.
 pose proof (move _ codomain) as db;rewrite replaced_rename,ArithmeticLiftedEnvironmentSyntax.lifted_rename in db.
 pose proof (move _ body) as dt;rewrite replaced_rename,ArithmeticLiftedEnvironmentSyntax.lifted_rename in dt.
 pose proof (move _ guarded) as future;rewrite ArithmeticFusedFutureGuardedWorld.all_ren,
  !ArithmeticBinaryConstructors.binary_rename in future.
 rewrite !ArithmeticBinaryConstructors.binary_rename in raw.
 eapply ArithmeticFusedFutureGuardedOutputs.abstraction;[exact model|exact da|exact sh|exact db|exact dt|exact raw|exact future].
Defined.
End Constructors.
End ArithmeticFusedFutureGuardedCompletion.
Print Assumptions ArithmeticFusedFutureGuardedCompletion.ready.
Print Assumptions ArithmeticFusedFutureGuardedCompletion.point.
Print Assumptions ArithmeticFusedFutureGuardedCompletion.result.
Print Assumptions ArithmeticFusedFutureGuardedCompletion.from_computed.
Print Assumptions ArithmeticFusedFutureGuardedCompletion.product.
Print Assumptions ArithmeticFusedFutureGuardedCompletion.abstraction.
