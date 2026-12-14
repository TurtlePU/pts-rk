(** At a captured application consume the two actual graded operand
    witnesses. The original closure and all of its body grade witnesses
    are obtained by opening the function's selective origin. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticEquality ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticOffsetIdentityBudget
 ArithmeticFusedZeroSelection ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext
 ArithmeticFusedFutureFamilyBinder ArithmeticFusedFutureGuardedFrame ArithmeticFusedGradedFunding
 ArithmeticFusedMemoryResult ArithmeticFusedMemoryActivation ArithmeticFusedMemoryCall ArithmeticFusedGradedCaptureBody
 ArithmeticFusedCapturedActivation ArithmeticFusedCapturedPrefix ArithmeticFusedBinderAssembly ArithmeticFusedBinderOutputs
 ArithmeticFusedEnvironmentWidth ArithmeticHereditaryFunctionality ArithmeticHereditaryNormalSyntax
 ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetParameters ArithmeticSupportedLiftResult ArithmeticLiftedEnvironmentSyntax
 ArithmeticTypedSourceProductTyping.
Module ArithmeticFusedMemoryApplication.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module A:=ArithmeticFusedMemoryActivation.ArithmeticFusedMemoryActivation.
Module C:=ArithmeticFusedMemoryCall.ArithmeticFusedMemoryCall.
Local Abbreviation pi:=(ArithmeticCheckerProgram.binary StructuralCodes.TPi).
Local Abbreviation app:=(ArithmeticCheckerProgram.binary StructuralCodes.TApp).
Local Abbreviation one:=(Succ Zero).
Local Abbreviation sort:=(ArithmeticCheckerProgram.unary StructuralCodes.TSort).
Local Abbreviation ext:=(ArithmeticCheckerProgram.binary StructuralCodes.GExtend).
Local Abbreviation MR:=ArithmeticFusedMemoryResult.point.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let x:=constr:(and_right _ _ _ h) in field x].
Local Lemma local_inst L t:ArithmeticFusedMemoryResult.E.sub (replace_zero t)
   (ArithmeticFusedMemoryResult.E.ren Datatypes.S L)=L.
Proof.
 unfold ArithmeticFusedMemoryResult.E.sub,ArithmeticFusedMemoryResult.E.ren;rewrite ArithmeticFusedMemoryResult.E.action_compose.
 rewrite <-(ArithmeticFusedMemoryResult.E.identity L) at 2.
 apply ArithmeticFusedMemoryResult.E.action_ext;intro x;apply ArithmeticEquality.instantiate_shift_term.
Qed.
Definition reclassify G O P tick L Q seed g t T u V W
 (h:derives G (MR O P tick L Q seed g t T u V)) (eq:derives G (Eq V W)):
 derives G (MR O P tick L Q seed g t T u W).
Proof.
 pose proof (eq_subst G V W (MR (rename_parameters Datatypes.S O) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P)
   (shift_term tick) (ArithmeticFusedMemoryResult.E.ren Datatypes.S L) (ArithmeticFusedMemoryResult.W.ren Datatypes.S Q)
   (shift_term seed) (shift_term g) (shift_term t) (shift_term T) (shift_term u) (Var 0))) as mv.
 unfold inst in mv;rewrite !ArithmeticFusedMemoryResult.point_sub,!parameters_inst,!ArithmeticTypingOffsetParameters.parameters_inst,
   !local_inst,!ArithmeticFusedFutureGuardedFrame.parameters_inst,!ArithmeticEquality.instantiate_shift_term in mv.
 exact (mv eq h).
Defined.
Section Application.
Variables (G:list formula) (O:parameters) (s:setup) (v:frame) (w Z:term) (ready:R.ready G s v w Z).
Local Abbreviation point g f T h V:=(ArithmeticFusedMemoryResult.point O (source s) (tick v) (local s v)
 (ArithmeticFusedFutureGuardedFrame.worlds s v) (ArithmeticFusedGradedFunding.seed s) g f T h V).
Definition with_activation gf ga f T arg U fn X Y u r
 (model:derives G (conditions O))
 (old:derives G (Le (ArithmeticFusedZeroSelection.old O) (width s)))
 (identity_room:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (paid:derives G (Le (A.charge O) (remaining v)))
 (function_ty:derives G (ArithmeticTypedEnvironmentSyntax.typing (classifier s) (arity v) (domain v) f T))
 (argument_ty:derives G (ArithmeticTypedEnvironmentSyntax.typing (classifier s) (arity v) (domain v) arg U))
 (function:derives G (point gf f T fn (pi X Y))) (arg_point:derives G (point ga arg U u X))
 (domain_zero:derives G (ArithmeticTypedEnvironmentSyntax.classified (interpretation s) Zero (depth v) (context v) X))
 (activated:derives G (ArithmeticFusedCapturedActivation.activated O (ArithmeticWorkerConstructionSetup.source (worker s))
    (source s) (ArithmeticFusedCapturedPrefix.target s v) (bound s) (tick v) (depth v) (context v) fn (pi X Y) r)):
 derives G (C.result O s v (app f arg) r).
Proof.
 pose (call:=A.funded G O s v w Z ready model old paid).
 eapply (C.run G O s v fn X Y u).
 - constructor;[exact call|exact (R.bound_eq ready)|eapply ArithmeticFusedGradedCaptureBody.initial;exact ready|
     eapply transitive;[exact identity_room|exact (ArithmeticFusedCapturedActivation.width_bound call)]| |].
   + eapply (ArithmeticFusedGradedCaptureBody.argument G s v w Z ga ready);[exact argument_ty|exact (and_left _ _ _ arg_point)|exact domain_zero].
   + eapply (ArithmeticFusedGradedCaptureBody.classifier_price G s v w Z gf ready);[exact function_ty|exact (and_left _ _ _ function)].
 - exact activated.
Defined.
Definition execute g f T arg U fn X Y u r
 (model:derives G (conditions O))
 (old:derives G (Le (ArithmeticFusedZeroSelection.old O) (width s)))
 (identity_room:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (paid:derives G (Le (A.charge O) (remaining v)))
 (normal:derives G (ArithmeticFusedFutureFamilyBinder.normal s (arity v) (app f arg)))
 (head:derives G (ArithmeticTypedEnvironmentSyntax.lambda fn))
 (function_ty:derives G (ArithmeticTypedEnvironmentSyntax.typing (classifier s) (arity v) (domain v) f T))
 (argument_ty:derives G (ArithmeticTypedEnvironmentSyntax.typing (classifier s) (arity v) (domain v) arg U))
 (function:derives G (point g f T fn (pi X Y))) (arg_point:derives G (point g arg U u X))
 (domain_zero:derives G (ArithmeticTypedEnvironmentSyntax.classified (interpretation s) Zero (depth v) (context v) X))
 (product:derives G (ArithmeticTypedEnvironmentSyntax.classified (interpretation s) r (depth v) (context v) (pi X Y))):
 derives G (C.result O s v (app f arg) r).
Proof.
 eapply (with_activation g g f T arg U fn X Y u r);[exact model|exact old|exact identity_room|exact paid|
 exact function_ty|exact argument_ty|exact function|exact arg_point|exact domain_zero|].
 eapply (A.activate G O s v w Z ready model old);[exact paid|exact function|exact normal|exact head|apply eq_reflexivity|exact product].
Defined.
(** Every replacement below is at the current execution prefix. The
    function and argument may have distinct source grades. *)
Definition application gf ga0 f arg Dom Cod fn V u U X Y a av b bv H0 VX VY
 (model:derives G (conditions O)) (old:derives G (Le (ArithmeticFusedZeroSelection.old O) (width s)))
 (identity_room:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (paid:derives G (Le (A.charge O) (remaining v)))
 (normal:derives G (ArithmeticFusedFutureFamilyBinder.normal s (arity v) (app f arg)))
 (head:derives G (ArithmeticTypedEnvironmentSyntax.lambda fn))
 (function_ty:derives G (ArithmeticTypedEnvironmentSyntax.typing (classifier s) (arity v) (domain v) f (pi Dom Cod)))
 (argument_ty:derives G (ArithmeticTypedEnvironmentSyntax.typing (classifier s) (arity v) (domain v) arg Dom))
 (function:derives G (point gf f (pi Dom Cod) fn V)) (arg_point:derives G (point ga0 arg Dom u U))
 (shift:derives G (ArithmeticSupportedLiftResult.shifted (interpretation s) (env v) H0))
 (dom:derives G (ArithmeticFusedBinderAssembly.point (classifier s) (interpretation s) one
   (arity v) (domain v) (depth v) (context v) (env v) Dom (sort a) X VX))
 (ran:derives G (ArithmeticFusedBinderAssembly.point (classifier s) (interpretation s) one
   (Succ (arity v)) (ext (domain v) Dom) (Succ (depth v)) (ext (context v) X) (ArithmeticLiftedEnvironmentSyntax.lifted H0)
   Cod (sort b) Y VY))
 (normal_product:derives G (ArithmeticHereditaryNormalSyntax.normal (classifier s) (arity v) (pi Dom Cod)))
 (ta:derives G (ArithmeticTypedEnvironmentSyntax.typing (classifier s) (arity v) (domain v) Dom (sort a)))
 (tb:derives G (ArithmeticTypedEnvironmentSyntax.typing (classifier s) (Succ (arity v)) (ext (domain v) Dom) Cod (sort b)))
 (ga:derives G (ArithmeticFusedBinderAssembly.grade (classifier s) a av))
 (gb:derives G (ArithmeticFusedBinderAssembly.grade (classifier s) b bv))
 (bx:derives G (Le X (ArithmeticFusedEnvironmentWidth.limit (bound s))))
 (by0:derives G (Le Y (ArithmeticFusedEnvironmentWidth.limit (bound s)))):
 derives G (C.result O s v (app f arg) one).
Proof.
 pose proof (R.facts ready R.Started) as started.
 assert (ms:derives G (conditions (classifier s))) by (field started).
 pose proof (and_right _ _ _ (and_left _ _ _ started)) as specs.
 pose proof (and_left _ _ _ (and_right _ _ _ specs)) as interp.
 pose proof (and_left _ _ _ (and_right _ _ _ interp)) as mj.
 pose proof (ArithmeticFusedBinderOutputs.binder G (interpretation s) false one (depth v) (env v) Dom Cod X Y H0 V mj
   (and_left _ _ _ dom) shift (and_left _ _ _ ran) (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ function)))))) as fun_eq.
 pose proof (ArithmeticHereditaryFunctionality.replace_unique G (ArithmeticFusedBinderAssembly.worker (interpretation s))
   one (depth v) (env v) Dom U X (ArithmeticFusedBinderAssembly.functional _ _ mj)
   (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ arg_point))))) (and_left _ _ _ dom)) as arg_eq.
 pose proof (reclassify _ _ _ _ _ _ _ _ _ _ _ _ _ function (ArithmeticEquality.symmetry _ _ _ fun_eq)) as fun_point.
 pose proof (reclassify _ _ _ _ _ _ _ _ _ _ _ _ _ arg_point arg_eq) as arg_at.
 pose proof (ArithmeticTypedSourceProductTyping.normal_children G (classifier s) (arity v) Dom Cod ms normal_product) as nfs.
 pose proof (A.source_ranks G O s v w Z ready (ArithmeticFusedGradedFunding.seed s) gf f Dom Cod fn (pi X Y) arg a av b bv
   fun_point normal head (and_left _ _ _ nfs) ta tb ga gb) as ranks.
 pose proof (A.domain_zero G s v w Z ready Dom a av bv X VX dom ga ranks) as zero.
 pose proof (A.application G O s v w Z ready model old (ArithmeticFusedGradedFunding.seed s) gf f Dom Cod fn (pi X Y)
   arg X Y a av b bv H0 VX VY paid fun_point normal head shift dom ran normal_product ta tb ga gb bx by0) as activated.
 eapply (with_activation gf ga0 f (pi Dom Cod) arg Dom fn X Y u one);
 [exact model|exact old|exact identity_room|exact paid|exact function_ty|exact argument_ty|exact fun_point|exact arg_at|exact zero|exact activated].
Defined.
End Application.
End ArithmeticFusedMemoryApplication.
Print Assumptions ArithmeticFusedMemoryApplication.execute.
Print Assumptions ArithmeticFusedMemoryApplication.application.
