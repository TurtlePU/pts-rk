(** Flat beta on an actually computed sibling, preserving support under future context extensions. The sequential body and codomain calls are both constructed in the comparison observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticFusedFutureBetaWorker ArithmeticFusedFlatPair ArithmeticFusedZeroFrameWitnesses ArithmeticTypedReplacementSyntax ArithmeticBoundedBlockMapping ArithmeticBoundedQuantifierBlocks ArithmeticLogicalDeductions ArithmeticIdentityReplaceSetup StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticClauseFormula
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedModelSyntax ArithmeticNumericEnvelopes ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetParameters ArithmeticSupportedEnvironmentSyntax
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureZeroImage ArithmeticFusedFutureZeroAppend
 ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroBinderBudget ArithmeticFusedZeroInitialFrame ArithmeticFusedFutureWorker.
Module ArithmeticFusedFlatFuture.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider.ArithmeticFusedZeroFrameProvider.
Local Abbreviation base:=ArithmeticFusedFutureWorldEnvironment.Parameters.
Local Abbreviation compact:=ArithmeticTypedModelSyntax.instance.
Local Abbreviation eta P:=(ArithmeticFusedFutureWorldEnvironment.construction P).
Local Abbreviation high P:=(ArithmeticFusedFutureWorldEnvironment.target P).
Local Abbreviation old O S Q K m k C n D E:=(ArithmeticSupportedEnvironmentSyntax.entries O S Q K m Zero k C n D Zero k C n D E).
Local Abbreviation ext:=(binary GExtend).
Import ArithmeticFusedFutureBetaWorker.ArithmeticFusedFutureBetaWorker ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Local Abbreviation move:=ArithmeticFusedFlatPair.move.
Local Abbreviation sequential:=ArithmeticFusedFlatPair.sequential.
Local Abbreviation comparison:=ArithmeticFusedFlatPair.comparison.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Definition answer F N (f:nat->term) x V:=And (ArithmeticTypedReplacementSyntax.point (classes F)(destination F)(worker_bound (terminal F))(worker_table (terminal F)) Zero (Succ(f 0))(f 1)(f 2)(f 3)(ext (f 4)(f 6))(f 10)(f 11) x V) (sequential N f x V).
Definition out F N f:=exists_block 2 (width F) (answer (up_family 2 F)(up_parameters 2 N)(move (fun i=>2+i) f)(Var 1)(Var 0)).
Definition pair G Id P O F N Q f (C:derives G (comparison Id P O (terminal F) N Q f))
 (R:derives G (result F (Succ(f 0))(f 1)(f 10)(f 11)(f 2)(f 3)(ext (f 4)(f 6)))):derives G (out F N f).
Proof. unfold out;eapply (ArithmeticBoundedBlockMapping.map_block 2 (width F));[|exact R].
 match goal with |-derives (?A0::?ctx) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 2 (width F) G A0);pose proof (here ctx A0) as p end.
 apply and_intro;[exact p|].
 eapply (ArithmeticFusedFlatPair.compare_flat _ (ArithmeticIdentityReplaceSetup.up_parameters 2 Id)(ArithmeticWorkerConstructionSetup.up_parameters 2 P)(up_parameters 2 O)(up_parameters 2 (terminal F))(up_parameters 2 N)(up_parameters 2 Q)(move (fun i=>2+i) f)(Var 1)(Var 0));
 [pose proof (mv _ C) as c;rewrite ArithmeticFusedFlatPair.comparison_ren in c;exact c|apply and_intro;get p].
Qed.
Definition fields k C n D E EnvShift u d t A v V (i:nat):=match i with
 |0=>k|1=>C|2=>n|3=>D|4=>E|5=>EnvShift|6=>u|8=>d|10=>t|11=>A|12=>v|13=>V|_=>Zero end.
Section Generated.
Variables (G:list formula) (O S N:parameters) (a:nat->term) (P:ArithmeticFusedFutureWorldEnvironment.parameters) (W:ArithmeticWorkerConstructionSetup.parameters)
 (k C A E t T u V m w R N0 J I body B:term) (S0:ArithmeticTypingOffsetParameters.parameters).
Let b:=locals a k C A.
Let F:=layout O S b.
Let P0:=image_root b P.
Let W0:=with_compact W w R N0 J I.
Variables (Id:ArithmeticIdentityReplaceSetup.parameters)(N1 Q:parameters)(d lifted v Z:term).
Let f:=fields k (ext C A)(a 6)(a 7) E lifted u d body B v Z.
Definition run (M:ready G F) (H:supplied G O S b)
 (MI:derives G (ArithmeticFusedFutureWorldEnvironment.initial P0)) (U:derives G (ArithmeticFusedFutureComputedEntry.joined P0 t T u V))
 (Y:derives G (ArithmeticFusedFutureZeroImage.prior O W0 N (high P0) m k C (a 6) (a 7) E A u V)) (C0:derives G (ArithmeticFusedFutureZeroImage.crossing P0 W0))
 (JV:derives G (ArithmeticFusedFutureZeroImage.shared (target_offset b) (high P0))) (CL:derives G (ArithmeticTypedEnvironmentSyntax.classified (high P0) Zero (a 6) (a 7) V))
 (OLD:derives G (old O S0 (target_offset b) (compact w R N0 J I) m k C (a 6) (a 7) E))
 (MK:derives G (ArithmeticTypedModelSyntax.point w R N0 J I))
 (LG:derives G (Le (ArithmeticNumericEnvelopes.ambient (ArithmeticFusedZeroInitialFrame.log_start w (ext C A) (a 7))) (a 1)))
 (BC:derives G (Le (ArithmeticTypedModelSyntax.model_limit w) (a 0))) (RES:derives G (Le (ArithmeticFusedZeroBinderBudget.seed (a 3) (a 2)) w))
 (BK:derives G (Le (Succ k) (a 3))) (BN:derives G (Le (a 6) (a 3))) (BE:derives G (Le (ext E u) (a 3))) (BL:derives G (Le m w))
 (storage:forall x,In x [R;N0;J;I]->derives G (Le x (box F)))
 (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing O (Succ k) (ext C A) body B))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O (Succ k) body))
 (C1:derives G (comparison Id W0 O (terminal F) N1 Q f)):derives G (out F N1 f).
Proof.
 eapply (pair G Id W0 O F N1 Q f);[exact C1|].
 eapply (ArithmeticFusedFutureBetaWorker.run G O S N a P W k C A E t T u V m w R N0 J I body B S0);
 [exact M|exact H|exact MI|exact U|exact Y|exact C0|exact JV|exact CL|exact OLD|exact MK|exact LG|exact BC|exact RES|exact BK|exact BN|exact BE|exact BL|exact storage|exact TY|exact NF].
Qed.
End Generated.
End ArithmeticFusedFlatFuture.
Print Assumptions ArithmeticFusedFlatFuture.run.
