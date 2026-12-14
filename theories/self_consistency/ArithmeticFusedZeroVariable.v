(** Lookup and classifier interpretation use different original observers:
    the lookup comes from the source typing clause, while its classification
    includes offset-derived types. The entry itself retains both origins. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseAssignments ArithmeticCallSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryProgram ArithmeticHereditaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax
 ArithmeticSupportedEnvironmentFrame ArithmeticSupportedEnvironmentSyntax ArithmeticSupportedEnvironmentInterpretation
 ArithmeticJointEnvironment ArithmeticJointApplicationAssembly ArithmeticJointStructuralCases ArithmeticFusedTerminalEnvironment
 ArithmeticEnvironmentLookupReconstruction ArithmeticFusedZeroApplicationRoom ArithmeticFusedZeroBinderRoom ArithmeticFusedZeroBinderClosure
 ArithmeticFusedZeroTypedApplication ArithmeticFusedZeroApplicationClosure ArithmeticScopeCarrier ArithmeticNormalCallBounds ArithmeticTypingNormality
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticUniformRawReplacement.
Module ArithmeticFusedZeroVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition witness G O S P Q N T J L r m C n D d k A l B Z i V
 (frame:derives G (ArithmeticSupportedEnvironmentFrame.frame S P Q J L m C n D d k A l B))
 (env:derives G (ArithmeticSupportedEnvironmentSyntax.environment O P Q N L r m C n D d k A l B Z))
 (MN:derives G (conditions N)) (MT:derives G (conditions T)) (cover:derives G (ArithmeticFusedTerminalEnvironment.covers N T))
 (index:derives G (Le (Succ i) k)) (lookup_source:derives G (lookup O A i V)):
 derives G (ArithmeticJointEnvironment.witness S T J L r k A l B Z i V).
Proof.
 eapply (ArithmeticFusedTerminalEnvironment.witness G S N T J);[exact MN|exact MT|exact cover|].
 eapply ArithmeticSupportedEnvironmentInterpretation.witness;[exact frame|].
 eapply ArithmeticSupportedEnvironmentSyntax.use_entries;[do 2 eapply and_right;exact env|exact index|exact lookup_source].
Defined.
Definition result S N Q H k C n D E a A:=ArithmeticTypedReplacementSyntax.result S Q H
 (worker_bound N) (worker_table N) Zero k C n D E (unary TVar a) A.
Lemma result_rename S N Q H k C n D E a A f:rename_formula f (result S N Q H k C n D E a A)=
 result (rename_parameters f S) (rename_parameters f N) (rename_parameters f Q) (rename_term f H) (rename_term f k)
 (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f a) (rename_term f A).
Proof. unfold result;rewrite ArithmeticTypedReplacementSyntax.result_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition entry G S N Q H k C n D E a i A u V
 (MN:derives G (conditions N)) (MQ:derives G (conditions Q))
 (SN:derives G (Le (syntax_bound N) (syntax_bound Q))) (NN:derives G (Le (normal_bound N) (normal_bound Q)))
 (room:derives G (Le (ArithmeticFusedZeroBinderRoom.worker H) (worker_bound N)))
 (bn:derives G (Le n H)) (be:derives G (Le E H)) (ba:derives G (Le (unary TVar a) H))
 (bv:derives G (Le V H)) (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N n E))
 (NA:derives G (ArithmeticFusedZeroTypedApplication.grade N a i))
 (HF:derives G (ArithmeticJointEnvironment.value S N Q Zero k C n D E i A u V)):
 derives G (result S N Q H k C n D E a A).
Proof.
 pose proof (and_left _ _ _ HF) as get.
 pose proof (ArithmeticEnvironmentLookupReconstruction.value_bound _ _ _ _ _ _ _ _ (worker_model _ _ MN) get) as small.
 assert (bu:derives G (Le u H)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact small|exact be]).
 eapply (ArithmeticJointStructuralCases.variable G S N Q H Zero k C n D E a i A u V);
 [exact MN|exact MQ|exact SN|exact NN|exact NE|exact NA|exact get|eapply and_left;eapply and_right;exact HF|
 eapply and_left;do 2 eapply and_right;exact HF|do 3 eapply and_right;exact HF|exact bu|exact bv|].
 exact (ArithmeticFusedZeroBinderRoom.replacing _ N H _ _ _ _ room bn be ba (ArithmeticFusedZeroBinderRoom.plain _ H _ bu)).
Defined.
Lemma large_rename H f:rename_term f (ArithmeticFusedZeroBinderRoom.large H)=ArithmeticFusedZeroBinderRoom.large (rename_term f H).
Proof. unfold ArithmeticFusedZeroBinderRoom.large;cbn [rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma worker_rename H f:rename_term f (ArithmeticFusedZeroBinderRoom.worker H)=ArithmeticFusedZeroBinderRoom.worker (rename_term f H).
Proof. unfold ArithmeticFusedZeroBinderRoom.worker,ArithmeticHereditaryProgram.query;rewrite ArithmeticCallSyntax.invoke_rename;
 cbn [map rename_term];rewrite large_rename;reflexivity. Qed.
Local Ltac lift_two L G H :=
 let V:=fresh "lifted" in pose proof (push 2 L G _ H) as V;
 unfold raise,ArithmeticFusedZeroApplicationRoom.context,ArithmeticFusedZeroTypedApplication.grade,ArithmeticFusedZeroApplicationRoom.size in V;
 repeat first [rewrite conditions_rename in V|rewrite ArithmeticHereditaryNormalSyntax.environment_rename in V|rewrite scoped_rename in V
 |rewrite ArithmeticNormalizedFacts.fact_rename in V|rewrite fact_rename in V|rewrite ArithmeticArgumentPruning.unary_rename in V
 |rewrite worker_rename in V|rewrite ArithmeticUniformRawReplacement.size_rename in V|progress cbn [rename_formula rename_term map] in V];
 apply under;exact V.
Definition variable G O S N Q A0 k C n D E a i A L
 (MO:derives G (conditions O)) (MN:derives G (conditions N)) (MQ:derives G (conditions Q))
 (SN:derives G (Le (syntax_bound N) (syntax_bound Q))) (NN:derives G (Le (normal_bound N) (normal_bound Q)))
 (SC:derives G (Le (ArithmeticScopeCarrier.scope_limit (Add (normal_bound O) (syntax_bound O))) (syntax_bound N)))
 (NC:derives G (Le (ArithmeticNormalCallBounds.both_head (Add (normal_bound O) (syntax_bound O)) (Add (normal_bound O) (syntax_bound O))) (normal_bound N)))
 (S0:derives G (Le (normal_bound O) A0))
 (SX:derives G (Le (ArithmeticFusedZeroApplicationRoom.size A0) (syntax_bound N)))
 (RW:derives G (Le (ArithmeticFusedZeroApplicationRoom.size A0) (worker_bound N)))
 (WH:derives G (Le (ArithmeticFusedZeroBinderRoom.worker (ArithmeticFusedZeroApplicationRoom.size A0)) (worker_bound N)))
 (ctx:derives G (ArithmeticFusedZeroApplicationRoom.context A0 n k E)) (SE:derives G (scoped N n k E))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N n E))
 (NA:derives G (ArithmeticFusedZeroTypedApplication.grade N a i))
 (source:derives G (typing O k C (unary TVar a) A))
 (HF:derives G (ArithmeticJointEnvironment.witness S N Q L Zero k C n D E i A)):
 derives G (result S N Q (ArithmeticFusedZeroApplicationRoom.size A0) k C n D E a A).
Proof.
 pose proof (ArithmeticTypingNormality.type_normal G _ _ _ _ _ _ _ _ k C (unary TVar a) A SC NC
   (original_model _ _ MO) (original_model _ _ MN) (normal_model _ _ MO) (normal_model _ _ MN) source) as normal.
 pose proof (ArithmeticFusedZeroBinderClosure.source_field _ O _ _ _ _ 2 _ source S0) as sa.
 pose proof (ArithmeticFusedZeroBinderClosure.source_field _ O _ _ _ _ 3 _ source S0) as sA.
 pose (H:=ArithmeticFusedZeroApplicationRoom.size A0).
 assert (embed:forall t,derives G (Le t A0)->derives G (Le t H)) by
 (intros t bt;eapply transitive;[exact bt|apply ArithmeticFusedZeroApplicationRoom.data_cover]).
 pose proof (embed (unary TVar a) sa) as ba.
 pose proof (embed _ (and_left _ _ _ ctx)) as bn. pose proof (embed _ (and_right _ _ _ (and_right _ _ _ ctx))) as be.
 unfold H in bn,be,ba;clear H embed.
 unfold ArithmeticJointEnvironment.witness in HF;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HF].
 unfold raise;rewrite result_rename.
 match goal with |-derives ?K _=>assert (bv:derives K (Le (Var 0) (up 2 (ArithmeticFusedZeroApplicationRoom.size A0)))) end.
 { unfold up,ArithmeticFusedZeroApplicationRoom.size;rewrite ArithmeticUniformRawReplacement.size_rename.
   eapply (ArithmeticFusedZeroApplicationRoom.field _ (up_parameters 2 N) (up 2 A0) (up 2 n) (up 2 k) (up 2 E) (up 2 A) (Var 0)).
   - lift_two L G MN.
   - lift_two L G SX.
   - lift_two L G RW.
   - lift_two L G ctx.
   - lift_two L G sA.
   - lift_two L G normal.
   - lift_two L G SE.
   - eapply and_left;eapply and_right;apply here. }
 eapply (entry _ (up_parameters 2 S) (up_parameters 2 N) (up_parameters 2 Q) (up 2 (ArithmeticFusedZeroApplicationRoom.size A0))
 (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E) (up 2 a) (up 2 i) (up 2 A) (Var 1) (Var 0));
 [lift_two L G MN|lift_two L G MQ|lift_two L G SN|lift_two L G NN| | | | |exact bv|lift_two L G NE|lift_two L G NA|apply here].
 - unfold up,ArithmeticFusedZeroApplicationRoom.size;rewrite ArithmeticUniformRawReplacement.size_rename;lift_two L G WH.
 - unfold up,ArithmeticFusedZeroApplicationRoom.size;rewrite ArithmeticUniformRawReplacement.size_rename;lift_two L G bn.
 - unfold up,ArithmeticFusedZeroApplicationRoom.size;rewrite ArithmeticUniformRawReplacement.size_rename;lift_two L G be.
 - unfold up,ArithmeticFusedZeroApplicationRoom.size;rewrite ArithmeticUniformRawReplacement.size_rename;lift_two L G ba.
Defined.
End ArithmeticFusedZeroVariable.
Print Assumptions ArithmeticFusedZeroVariable.witness.
Print Assumptions ArithmeticFusedZeroVariable.variable.
