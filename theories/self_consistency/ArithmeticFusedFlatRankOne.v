(** Run the fixed-observer rank-one contraction on a genuine computed sibling. The same bounded pair carries the Apply, both substitutions, its typed normal output, and the smaller origin for every functional return. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFusedFlatHistory ArithmeticFusedSpineReplay ArithmeticFusedMixedTelescope ArithmeticFusedBinderAssembly ArithmeticFusedZeroTotality ArithmeticFusedReturnedOrigin ArithmeticFusedFlatFuture ArithmeticFusedFlatCall ArithmeticFusedFutureBetaWorker ArithmeticFusedFlatPair ArithmeticFusedZeroFrameWitnesses ArithmeticTypedReplacementSyntax ArithmeticBoundedBlockMapping ArithmeticBoundedQuantifierBlocks ArithmeticLogicalDeductions ArithmeticIdentityReplaceSetup StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticClauseFormula
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedModelSyntax ArithmeticNumericEnvelopes ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetParameters ArithmeticSupportedEnvironmentSyntax
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureZeroImage ArithmeticFusedFutureZeroAppend
 ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroBinderBudget ArithmeticFusedZeroInitialFrame ArithmeticFusedFutureWorker.
Module ArithmeticFusedFlatRankOne.
Import ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider.ArithmeticFusedZeroFrameProvider.
Local Abbreviation base:=ArithmeticFusedFutureWorldEnvironment.Parameters.
Local Abbreviation compact:=ArithmeticTypedModelSyntax.instance.
Local Abbreviation eta P:=(ArithmeticFusedFutureWorldEnvironment.construction P).
Local Abbreviation high P:=(ArithmeticFusedFutureWorldEnvironment.target P).
Local Abbreviation old O S Q K m k C n D E:=(ArithmeticSupportedEnvironmentSyntax.entries O S Q K m Zero k C n D Zero k C n D E).
Local Abbreviation ext:=(binary GExtend).
Import ArithmeticFusedFutureBetaWorker.ArithmeticFusedFutureBetaWorker.
Local Abbreviation fields:=ArithmeticFusedFlatFuture.fields.
Local Abbreviation comparison:=ArithmeticFusedFlatPair.comparison.
Section Generated.
Variables (G:list formula) (O S N:parameters) (a:nat->term) (P:ArithmeticFusedFutureWorldEnvironment.parameters) (W:ArithmeticWorkerConstructionSetup.parameters)
 (k C A E t T u V m w R N0 J I body B:term) (S0:ArithmeticTypingOffsetParameters.parameters).
Let b:=locals a k C A.
Let F:=layout O S b.
Let P0:=image_root b P.
Let W0:=with_compact W w R N0 J I.
Variables (Id:ArithmeticIdentityReplaceSetup.parameters)(N1 Q:parameters)(d lifted v Z:term).
Let f:=fields k (ext C A)(a 6)(a 7) E lifted u d body B v Z.
Theorem run ann c j (M:ready G F) (H:supplied G O S b)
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
 (C1:derives G (comparison Id W0 O (terminal F) N1 Q f))
 (TC:derives G (ArithmeticTypedEnvironmentSyntax.typing O (Succ k)(ext C A) B (unary TSort c))) (NC:derives G (ArithmeticFusedBinderAssembly.grade O c j))
 (cost:derives G (ArithmeticFusedFlatCall.cover (destination F) N1 (width F) f ann)):derives G (ArithmeticFusedFlatCall.result O F N1 f ann j).
Proof.
 pose proof (ArithmeticFusedFutureZeroAppend.computed G P0 O W0 N S0 (source_offset b) m k C E A t T u V MI U Y C0 JV CL OLD) as Z0.
 pose proof (ArithmeticFusedFutureWorker.initialize G O S b M H w R N0 J I m (ext E u) MK LG BC RES BK BN BE BL Z0) as st.
 pose (v0:=ArithmeticFusedZeroInitialFrame.fields (compact w R N0 J I) (ext C A) m (a 6)(a 7)(ext E u)).
 assert (fr:ArithmeticFusedReturnedOrigin.frame G O S b v0 (Succ k)(ext C A)).
 { constructor;[exact M|exact H| |exact st].
   apply (ArithmeticFusedZeroInitialFrame.bounded_fields G O S b H v0 (Succ k)(ext C A) st).
   intros i lo hi;destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];try lia;apply storage;cbn [In ArithmeticFusedZeroInitialFrame.fields v0];auto. }
 pose proof (ArithmeticFusedZeroTotality.total G O S b M H v0 (Succ k)(ext C A) body B (ArithmeticFusedReturnedOrigin.bounded fr) TY
 (ArithmeticFusedZeroInitialFrame.normalized G O S b M _ _ NF) st) as flat.
 eapply (ArithmeticFusedFlatCall.complete G O S b v0 N1 f ann c j fr);try reflexivity.
 - unfold ArithmeticFusedFlatCall.source;apply and_intro;[exact TY|apply and_intro;[exact NF|apply and_intro;[exact TC|exact NC]]].
 - exact cost.
 - exact (ArithmeticFusedFlatFuture.pair G Id W0 O F N1 Q f C1 flat).
Qed.
Local Ltac get H0:=first [exact H0|exact (and_left _ _ _ H0)|let T0:=constr:(and_right _ _ _ H0) in get T0].
Theorem recurrent ann c j (M:ready G F) (H:supplied G O S b)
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
 (C1:derives G (comparison Id W0 O (terminal F) N1 Q f))
 (TC:derives G (ArithmeticTypedEnvironmentSyntax.typing O (Succ k)(ext C A) B (unary TSort c))) (NC:derives G (ArithmeticFusedBinderAssembly.grade O c j))
 (cost:derives G (ArithmeticFusedFlatCall.cover (destination F) N1 (width F) f ann))
 (R0:derives G (ArithmeticFusedSpineReplay.resources O (compact w R N0 J I)(terminal F)(ArithmeticFusedFlatHistory.visible O m))):derives G (ArithmeticFusedFlatHistory.outcome O (compact w R N0 J I) F N1 f ann j).
Proof.
 pose proof (ArithmeticFusedFutureZeroImage.before G P0 O W0 N m k C E A t T u V MI U Y C0 CL) as nx.
 pose proof (ArithmeticFusedMixedTelescope.append _ O W0 N (high P0) m k C (a 6)(a 7) E A u V nx) as ext0.
 eapply (ArithmeticFusedFlatHistory.attach G O (compact w R N0 J I) F N1 m f ann j).
 - pose proof (and_left _ _ _ ext0) as env;pose proof (and_left _ _ _ env) as scope;pose proof (and_left _ _ _ (and_right _ _ _ env)) as nenv.
   unfold ArithmeticFusedFlatHistory.base;apply and_intro;[exact TY|apply and_intro;[exact NF|apply and_intro;[apply and_intro;[exact scope|exact nenv]|]]].
   apply and_intro;[eapply and_right;exact ext0|].
   do 2 (apply and_intro;[get Y|]);get Y.
 - exact R0.
 - exact (run ann c j M H MI U Y C0 JV CL OLD MK LG BC RES BK BN BE BL storage TY NF C1 TC NC cost).
Qed.
End Generated.
End ArithmeticFusedFlatRankOne.
Print Assumptions ArithmeticFusedFlatRankOne.recurrent.
