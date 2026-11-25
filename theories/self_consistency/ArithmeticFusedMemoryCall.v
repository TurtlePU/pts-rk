(** Open the actual activated closure, recover its five original grade
    witnesses, and execute its rank-zero body in that observer. The answer
    carries destination typing and the origin needed if it returns a lambda. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticBoundedClauseSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters
 ArithmeticPrefixTypingSupport ArithmeticWorkerConstructionSetup ArithmeticGroundHornSyntax
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedCapturedOrigin ArithmeticFusedCapturedPrefix
 ArithmeticFusedCapturedMemory ArithmeticFusedCapturedActivation ArithmeticFusedCapturedNumerics
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureMapChoice ArithmeticFusedFutureWorldEnvironment
 ArithmeticFusedRankOneReplaySyntax ArithmeticFusedAtomicAppendBudget ArithmeticFusedComputedArgument
 ArithmeticFusedCapturedContractionBody ArithmeticWorkerBodyParallelResetGrade ArithmeticOffsetIdentityBudget.
Module ArithmeticFusedMemoryCall.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module A:=ArithmeticFusedCapturedActivation.ArithmeticFusedCapturedActivation.
Module C:=ArithmeticFusedCapturedMemory.ArithmeticFusedCapturedMemory.
Module E:=ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module H:=ArithmeticWorkerBodyParallelResetGrade.ArithmeticWorkerBodyParallelResetGrade.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation dst s v:=(ArithmeticFusedCapturedPrefix.target s v).
Local Abbreviation pi:=(ArithmeticCheckerProgram.binary TPi).
Local Abbreviation lam:=(ArithmeticCheckerProgram.binary TLam).
Local Abbreviation rn:=rename_term.
Local Abbreviation raised:=ArithmeticFusedZeroFrameWitnesses.raised.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation cap:=ArithmeticFusedCapturedNumerics.width.
Local Abbreviation point O s v fn X Y q k B E0 t T:=(C.origin_point O (K s) (source s) (dst s v)
 (bound s) (tick v) (depth v) (context v) fn (pi X Y) q k B E0 t T).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].

Definition returned O K0 J P Q0 m tick0 n D parent r y V:=And (ArithmeticTypedEnvironmentSyntax.typing J n D y V)
 (And (ArithmeticTypedEnvironmentSyntax.classified J r n D V) (C.selective O K0 P Q0 m tick0 n D parent y V)).
Definition result_at O K0 J P Q0 m tick0 n D L parent r:=exists_block 2 L (returned (up_parameters 2 O)
 (up_parameters 2 K0) (up_parameters 2 J) (Q.up_parameters 2 P) (Q.up_parameters 2 Q0)
 (up 2 m) (up 2 tick0) (up 2 n) (up 2 D) (up 2 parent) (up 2 r) (Var 1) (Var 0)).
Definition result O s v parent r:=result_at O (K s) (interpretation s) (source s) (dst s v)
 (bound s) (tick v) (depth v) (context v) (cap O s) parent r.
Lemma returned_ren O K0 J P Q0 m tick0 n D parent r y V f:rename_formula f (returned O K0 J P Q0 m tick0 n D parent r y V)=
 returned (rename_parameters f O) (rename_parameters f K0) (rename_parameters f J) (Q.rename_parameters f P)
 (Q.rename_parameters f Q0) (rn f m) (rn f tick0) (rn f n) (rn f D) (rn f parent) (rn f r) (rn f y) (rn f V).
Proof. unfold returned;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,
 ArithmeticTypedEnvironmentSyntax.classified_rename,C.selective_ren;reflexivity. Qed.
Lemma result_ren O s v parent r f:rename_formula f (result O s v parent r)=result
 (rename_parameters f O) (move_setup f s) (move_frame f v) (rn f parent) (rn f r).
Proof. unfold result,result_at;rewrite ArithmeticBoundedClauseSyntax.block_rename,returned_ren,!up_parameters_rename,
 !Q.up_parameters_rename,ArithmeticFusedCapturedNumerics.width_ren,!ArithmeticBoundedClauseSyntax.up_rename,
 source_ren,interp_ren,ArithmeticFusedCapturedPrefix.target_ren;reflexivity. Qed.
Definition observe G O s v parent r q k B E0 t T b
 (h:derives G (C.answer O (K s) (interpretation s) (source s) (dst s v) (bound s) q (tick v) (cap O s)
 k B (depth v) (context v) E0 t T b r)):derives G (result O s v parent r).
Proof.
 unfold result,result_at;eapply ArithmeticBoundedBlockMapping.map_block;[|exact h].
 match goal with |-derives (?h0::?J) _=>pose proof (here J h0) as actual end.
 apply and_intro;[field (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ actual)))|].
 apply and_intro;[field (and_right _ _ _ (and_left _ _ _ actual))|].
 eapply C.selective_of_answer_point;apply here.
Defined.

Record inputs G O s v X Y u:=Inputs {
 activation:A.requirements G O s v;
 size:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s);
 initial:derives G (E.initial (local s v));
 reserve:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (bound s));
 argument:derives G (ArithmeticFusedComputedArgument.atom (local s v) u X);
 product_price:derives G (Le (pi X Y) (ArithmeticFusedRankOneReplaySyntax.sibling (bound s)))
}.
Arguments activation {G O s v X Y u} _.
Arguments size {G O s v X Y u} _.
Arguments initial {G O s v X Y u} _.
Arguments reserve {G O s v X Y u} _.
Arguments argument {G O s v X Y u} _.
Arguments product_price {G O s v X Y u} _.
Lemma atom_ren L u X f:rename_formula f (ArithmeticFusedComputedArgument.atom L u X)=
 ArithmeticFusedComputedArgument.atom (E.ren f L) (rn f u) (rn f X).
Proof. unfold ArithmeticFusedComputedArgument.atom,Not;cbn [rename_formula];rewrite
 ArithmeticCheckerFacts.fact_rename,ArithmeticHereditaryNormalSyntax.normal_rename,
 ArithmeticTypedEnvironmentSyntax.lambda_rename,ArithmeticPrefixTypingSupport.support_rename,
 ArithmeticFusedAtomicAppendBudget.budget_ren,ArithmeticFusedRankOneReplaySyntax.sibling_ren;reflexivity. Qed.
Definition transfer G J f O s v X Y u (mv:move G J f) (p:inputs G O s v X Y u):
 inputs J (rename_parameters f O) (move_setup f s) (move_frame f v) (rn f X) (rn f Y) (rn f u).
Proof. constructor.
 - exact (A.transfer _ _ _ mv _ _ _ (activation p)).
 - change (rn f (bound s)=ArithmeticFusedFutureMapChoice.visible (rn f (width s)) (rn f (duration s))).
   rewrite (size p),ArithmeticFusedFutureMapChoice.visible_ren;reflexivity.
 - pose proof (mv _ (initial p)) as h;rewrite E.initial_ren,local_ren in h;exact h.
 - pose proof (mv _ (reserve p)) as h;cbn [rename_formula] in h;rewrite ArithmeticOffsetIdentityBudget.reserve_ren in h;exact h.
 - pose proof (mv _ (argument p)) as h;rewrite atom_ren,local_ren in h;exact h.
 - pose proof (mv _ (product_price p)) as h;cbn [rename_formula] in h;rewrite ArithmeticBinaryConstructors.binary_rename,
    ArithmeticFusedRankOneReplaySyntax.sibling_ren in h;exact h.
Defined.
Definition literal_origin G O K0 P Q0 m tick0 n D fn V q k B E0 t T ann body
 (same:derives G (ArithmeticTypedEnvironmentSyntax.lambda_point t ann body))
 (mem:derives G (C.origin_point O K0 P Q0 m tick0 n D fn V q k B E0 t T)):
 derives G (C.origin_point O K0 P Q0 m tick0 n D fn V q k B E0 (lam ann body) T).
Proof.
 pose proof (eq_subst G t (lam ann body) (C.origin_point (rename_parameters Datatypes.S O)
 (rename_parameters Datatypes.S K0) (Q.rename_parameters Datatypes.S P) (Q.rename_parameters Datatypes.S Q0)
 (shift_term m) (shift_term tick0) (shift_term n) (shift_term D) (shift_term fn) (shift_term V) (shift_term q)
 (shift_term k) (shift_term B) (shift_term E0) (Var 0) (shift_term T))) as transit.
 unfold inst in transit;rewrite !C.origin_point_sub,!parameters_inst,!Q.parameters_inst,
 !ArithmeticEquality.instantiate_shift_term in transit;exact (transit same mem).
Defined.
Definition move_origin G J f O s v fn X Y q k B E0 t T (mv:move G J f)
 (mem:derives G (point O s v fn X Y q k B E0 t T)):
 derives J (point (rename_parameters f O) (move_setup f s) (move_frame f v) (rn f fn) (rn f X) (rn f Y)
 (rn f q) (rn f k) (rn f B) (rn f E0) (rn f t) (rn f T)).
Proof. pose proof (mv _ mem) as h;rewrite C.origin_point_ren,source_ren,ArithmeticFusedCapturedPrefix.target_ren,
 ArithmeticBinaryConstructors.binary_rename in h;exact h. Defined.

Definition grades G O s v fn X Y u q k B E0 ann tm T parent r (data:inputs G O s v X Y u)
 (mem:derives G (point O s v fn X Y q k B E0 (lam ann tm) T))
 (opened:derives G (H.exposed O k B ann tm T r)):derives G (result O s v parent r).
Proof.
 eapply eliminate;[|exact opened]. unfold raise;rewrite result_ren.
 pose (f:=fun i:nat=>5+i).
 match goal with |-derives (?h0::?J) _=>pose (mv:=raised 5 (normal_bound O) G h0) end.
 pose (data':=transfer _ _ f O s v X Y u mv data).
 pose proof (move_origin _ _ f _ _ _ _ _ _ _ _ _ _ _ _ mv mem) as mem'.
 rewrite ArithmeticBinaryConstructors.binary_rename in mem'.
 eapply observe;eapply (ArithmeticFusedCapturedContractionBody.total _ (rename_parameters f O)
   (source (move_setup f s)) (move_setup f s) (move_frame f v)
   (rn f fn) (rn f q) (rn f k) (rn f B) (rn f E0) (rn f ann) (rn f tm) (rn f T) (rn f r)
   (Var 4) (Var 3) (Var 2) (Var 1) (Var 0) (rn f X) (rn f Y) (rn f u));
 [exact (activation data')|exact (size data')|exact mem'|apply here|exact (initial data')|
  exact (reserve data')|exact (argument data')|exact (product_price data')].
Defined.
Definition located G O s v fn X Y u q k B E0 t T parent r (data:inputs G O s v X Y u)
 (mem:derives G (point O s v fn X Y q k B E0 t T))
 (opened:derives G (ArithmeticFusedCapturedOrigin.proper O k B t T r)):derives G (result O s v parent r).
Proof.
 eapply eliminate;[|exact opened];unfold raise;rewrite result_ren.
 pose (f:=fun i:nat=>2+i).
 match goal with |-derives (?h0::?J) _=>pose (mv:=raised 2 t G h0);pose proof (here J h0) as both end.
 eapply (grades _ (rename_parameters f O) (move_setup f s) (move_frame f v) (rn f fn)
   (rn f X) (rn f Y) (rn f u) (rn f q) (rn f k) (rn f B) (rn f E0) (Var 1) (Var 0) (rn f T)).
 - exact (transfer _ _ f _ _ _ _ _ _ mv data).
 - eapply literal_origin;[exact (and_left _ _ _ both)|exact (move_origin _ _ f _ _ _ _ _ _ _ _ _ _ _ _ mv mem)].
 - exact (and_right _ _ _ both).
Defined.
Definition run G O s v fn X Y u parent r (data:inputs G O s v X Y u)
 (active:derives G (A.activated O (K s) (source s) (dst s v) (bound s) (tick v)
   (depth v) (context v) fn (pi X Y) r)):derives G (result O s v parent r).
Proof.
 eapply eliminate;[|exact active];unfold raise;rewrite result_ren.
 pose (f:=fun i:nat=>6+i).
 match goal with |-derives (?h0::?J) _=>pose (mv:=raised 6 (C.origin_box O (bound s)) G h0);pose proof (here J h0) as both end.
 eapply (located _ (rename_parameters f O) (move_setup f s) (move_frame f v) (rn f fn)
  (rn f X) (rn f Y) (rn f u) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
 - exact (transfer _ _ f _ _ _ _ _ _ mv data).
 - pose proof (and_left _ _ _ both) as mem;unfold up in mem;rewrite ArithmeticBinaryConstructors.binary_rename in mem.
   match type of mem with derives ?J _=>change (derives J (C.origin_point (rename_parameters f O) (rename_parameters f (K s))
      (Q.rename_parameters f (source s)) (Q.rename_parameters f (dst s v)) (rn f (bound s))
      (rn f (tick v)) (rn f (depth v)) (rn f (context v)) (rn f fn) (pi (rn f X) (rn f Y))
      (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))) in mem end.
   rewrite (source_ren s f),(ArithmeticFusedCapturedPrefix.target_ren s v f) in mem;exact mem.
 - exact (and_right _ _ _ both).
Defined.
End ArithmeticFusedMemoryCall.
Print Assumptions ArithmeticFusedMemoryCall.run.
