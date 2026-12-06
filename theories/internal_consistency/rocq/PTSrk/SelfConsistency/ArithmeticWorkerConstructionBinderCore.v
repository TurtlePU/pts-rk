(** Product/lambda recursion consumes the two constructive induction results.
    The actual destination environment shift comes from the rooted lift. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticBinaryConstructors ArithmeticLiftedEnvironmentSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalOperations ArithmeticHereditaryNaturalitySetup ArithmeticWorkerConstructionMode ArithmeticWorkerSourceScope ArithmeticWorkerTransportBinders ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionOperations ArithmeticWorkerConstructionBounds ArithmeticWorkerConstructionUse.
Module ArithmeticWorkerConstructionBinderCore.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionBounds.ArithmeticWorkerConstructionBounds.
Import ArithmeticWorkerTransportBinders.ArithmeticWorkerTransportBinders.
Definition construct G mode P lam r n E X a b a' b' k F D c d
 (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace)
 [r;n;E;binary (tag (binder_node lam)) a b;binary (tag (binder_node lam)) a' b']))
 (IA:derives G (replace_result P r n E a a')) (IB:derives G (replace_result P r (Succ n) (lifted X) b b'))
 (OS:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvShift) [E;X]))
 (BX:derives G (Le (lifted X) (worker_bound P))) (NE:derives G (source_environment P n E))
 (HK:derives G (Le k n)) (BS:derives G (Le (binary (tag (binder_node lam)) c d) (range_bound P)))
 (RF:derives G (rooted P n F)) (RD:derives G (rooted P (Succ n) (lifted D)))
 (HE:derives G (relation mode P k E F))
 (DS:derives G (fact (ArithmeticHereditaryNaturalitySetup.worker_table (transport P)) (Succ (range_bound P)) (slot EnvShift) [F;D]))
 (IC:derives G (input mode P k a c)) (ID:derives G (input mode P (Succ k) b d)) :
 derives G (replace_witness P r (Succ n) k F (binary (tag (binder_node lam)) c d) (binary (tag (binder_node lam)) a' b')).
Proof.
 pose proof (ArithmeticWorkerConstructionOperations.source_field G P Replace _ 1 HF) as Bn.
 pose proof (successor_bound G P n HM Bn) as BN.
 pose proof (ArithmeticWorkerConstructionOperations.state_bound G P n F HM RF) as BF.
 pose proof (ArithmeticWorkerConstructionOperations.state_bound G P (Succ n) (lifted D) HM RD) as BD.
 pose proof (first_child G P (tag (binder_node lam)) c d BS) as BC.
 pose proof (second_child G P (tag (binder_node lam)) c d BS) as Bbody.
 assert (BK:derives G (Le k (range_bound P))) by (eapply transitive;[exact HK|exact (source_field G P Replace _ 1 HM HF)]).
 assert (BK1:derives G (Le (Succ k) (range_bound P))) by (eapply transitive;[apply successor_monotone;exact HK|exact BN]).
 assert (BK2:derives G (Le (Succ (Succ k)) (range_bound P))) by (eapply transitive;[apply successor_monotone,successor_monotone;exact HK|exact (two_successors G P n HM Bn)]).
 assert (BXL:derives G (Le (lifted X) (range_bound P))) by (eapply transitive;[exact BX|exact (ArithmeticWorkerConstructionOperations.source_worker_cover G P HM)]).
 assert (NB:derives G (source_environment P (Succ n) (lifted X))).
 { exact (ArithmeticHereditaryNormalOperations.lifted_normal G (source P) n E X (source_conditions G P HM) Bn BX NE OS). }
 assert (EL:derives G (relation mode P (Succ k) (lifted X) (lifted D))).
 { exact (ArithmeticWorkerConstructionMode.environment_lift G mode (transport P) k E F X D (transport_conditions G P HM) BK2 BXL BD HE (ArithmeticWorkerConstructionOperations.export_source G P EnvShift _ HM OS) DS). }
 pose proof (ArithmeticWorkerConstructionUse.replacement G mode P r n E a a' k F c IA NE BK BF BC HK RF HE IC) as CA.
 pose proof (ArithmeticWorkerConstructionUse.replacement G mode P r (Succ n) (lifted X) b b' (Succ k) (lifted D) d IB NB BK1 BD Bbody (successor_monotone G k n HK) RD EL ID) as CB.
 pose proof (ArithmeticWorkerSourceScope.replacement G (source P) (scope_bound P) (scope_table P) r n E _ _ (source_conditions G P HM) (scope_model G P HM) (source_scope_include G P HM) (source_scope_cover G P HM) HF NE) as SS.
 eapply ArithmeticWorkerTransportBinders.construct;
 [exact (transport_conditions G P HM)|exact (scope_model G P HM)|exact (destination_model G P HM)|exact (replacement_cover G P HM)|exact (composite_cover G P HM)|exact (ArithmeticWorkerConstructionOperations.shift_cover G P HM)|exact (output_cover G P HM)|exact HK|exact SS|exact (source_field G P Replace _ 0 HM HF)|exact BN|exact BF|exact BS|exact (ArithmeticWorkerConstructionOperations.export_destination G P EnvShift _ HM DS)|exact CA|exact CB].
Defined.
End ArithmeticWorkerConstructionBinderCore.
Print Assumptions ArithmeticWorkerConstructionBinderCore.construct.
