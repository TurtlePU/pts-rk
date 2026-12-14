(** A single bounded pair of physical outputs. Its statement mentions the
    worker and typing tables but is independent of the selected window. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticCheckerProgram ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets
 ArithmeticFusedOuterEndpointPair ArithmeticSourceTypedEndpoint ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticTypedVariable ArithmeticArgumentPruning
 ArithmeticFusedFutureFrameEntries ArithmeticWorkerConstructionSetup ArithmeticFusedOuterBinderInputs ArithmeticFusedEnvironmentWidth.
Module ArithmeticFusedOuterEndpointPacket.
Import StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation rep:=ArithmeticTypedEnvironmentSyntax.replaced.
Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation rn:=rename_term.
Definition point K P n D E t B c u V:=And (rep K (Succ Zero) n E t u) (And (rep K (Succ Zero) n E B V) (typed P n D u V c)).
Definition result K P n D E t B c b:=ArithmeticBoundedQuantifierBlocks.exists_block 2 b
 (point (up_parameters 2 K) (up_parameters 2 P) (up 2 n) (up 2 D) (up 2 E) (up 2 t) (up 2 B) (up 2 c) (Var 1) (Var 0)).
Lemma point_ren K P n D E t B c u V f:rename_formula f (point K P n D E t B c u V)=
 point (rename_parameters f K) (rename_parameters f P) (rn f n) (rn f D) (rn f E) (rn f t) (rn f B) (rn f c) (rn f u) (rn f V).
Proof. unfold point;cbn [rename_formula];rewrite !ArithmeticTypedEnvironmentSyntax.replaced_rename,ArithmeticSourceTypedEndpoint.typed_ren;reflexivity. Qed.
Lemma result_ren K P n D E t B c b f:rename_formula f (result K P n D E t B c b)=
 result (rename_parameters f K) (rename_parameters f P) (rn f n) (rn f D) (rn f E) (rn f t) (rn f B) (rn f c) (rn f b).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,!up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Definition introduce G K P n D E t B c b u V (bu:derives G (Le u b)) (bv:derives G (Le V b))
 (h:derives G (point K P n D E t B c u V)):derives G (result K P n D E t B c b).
Proof.
 unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>V|_=>u end)).
 - intros [|[|i]] hi;try lia;assumption.
 - unfold point,ArithmeticSourceTypedEndpoint.typed,ArithmeticTypedSourcePackets.sort;cbn [subst_formula];
   rewrite !ArithmeticTypedEnvironmentSyntax.replaced_subst,!ArithmeticTypedEnvironmentSyntax.typing_subst,
   !ArithmeticHereditaryNormalSyntax.normal_subst,ArithmeticTypedVariable.unary_subst,!parameters_assign,!ArithmeticLocalAssignments.assign_up;exact h.
Defined.
Definition collect G O s v g t B c (model:derives G (conditions (ArithmeticWorkerConstructionSetup.source (worker s))))
 (subject:derives G (ArithmeticFusedOuterBinderInputs.result O s v g t B))
 (classifier:derives G (ArithmeticFusedOuterBinderInputs.result O s v g B (unary TSort c))):
 derives G (result (ArithmeticWorkerConstructionSetup.source (worker s)) (interpretation s) (depth v) (context v) (env v) t B c
 (ArithmeticFusedEnvironmentWidth.limit (bound s))).
Proof.
 eapply ArithmeticFusedOuterEndpointPair.both;[exact model|exact subject|exact classifier|].
 intros J f mv u V bu bv h;rewrite result_ren,interp_ren,ArithmeticFusedEnvironmentWidth.limit_ren.
 eapply introduce;[exact bu|exact bv|exact h].
Defined.
End ArithmeticFusedOuterEndpointPacket.
Print Assumptions ArithmeticFusedOuterEndpointPacket.collect.
