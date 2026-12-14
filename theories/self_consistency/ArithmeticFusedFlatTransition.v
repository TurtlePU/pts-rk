(** A rank-one spine returns to its original source fields at each functional
    result. The next contraction carries the extended telescope and exact
    supported entries along with the two replacement and application rows. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFusedFlatHistory ArithmeticFusedSpineReplay ArithmeticFusedMixedTelescope ArithmeticFusedBinderAssembly ArithmeticFusedZeroTotality ArithmeticFusedReturnedOrigin ArithmeticFusedFlatFuture ArithmeticFusedFlatCall ArithmeticFusedFutureBetaWorker ArithmeticFusedFlatPair ArithmeticFusedZeroFrameWitnesses ArithmeticTypedReplacementSyntax ArithmeticBoundedBlockMapping ArithmeticBoundedQuantifierBlocks ArithmeticLogicalDeductions ArithmeticIdentityReplaceSetup StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticClauseFormula
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedModelSyntax ArithmeticNumericEnvelopes ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetParameters ArithmeticSupportedEnvironmentSyntax
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureZeroImage ArithmeticFusedFutureZeroAppend
 ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroBinderBudget ArithmeticFusedZeroInitialFrame ArithmeticFusedFutureWorker.
From PTSrk.SelfConsistency Require Import ArithmeticFusedFlatRequest ArithmeticFusedFlatRated ArithmeticFusedFlatGrades
 ArithmeticJointEnvironment ArithmeticFusedSpineOrigin ArithmeticFusedSpineExtension ArithmeticFusedSpineImages
 ArithmeticFusedSpineVariableResult ArithmeticFusedDataEnvironment ArithmeticSupportedLiftResult ArithmeticTypingContext
 ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticScopeCarrier ArithmeticFormulaActions ArithmeticFusedWorkerRow.
Module ArithmeticFusedFlatTransition.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation context:=ArithmeticFusedMixedTelescope.context.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation lam:=(ArithmeticCheckerProgram.binary StructuralCodes.TLam).
Local Abbreviation pi:=(ArithmeticCheckerProgram.binary StructuralCodes.TPi).
Import ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider.ArithmeticFusedZeroFrameProvider.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Local Abbreviation base:=ArithmeticFusedFutureWorldEnvironment.Parameters.
Local Abbreviation compact:=ArithmeticTypedModelSyntax.instance.
Local Abbreviation eta P:=(ArithmeticFusedFutureWorldEnvironment.construction P).
Local Abbreviation high P:=(ArithmeticFusedFutureWorldEnvironment.target P).
Local Abbreviation old O S Q K m k C n D E:=(ArithmeticSupportedEnvironmentSyntax.entries O S Q K m Zero k C n D Zero k C n D E).
Local Abbreviation ext:=(binary GExtend).
Import ArithmeticFusedFutureBetaWorker.ArithmeticFusedFutureBetaWorker.
Local Abbreviation fields:=ArithmeticFusedFlatFuture.fields.
Local Abbreviation comparison:=ArithmeticFusedFlatPair.comparison.
Definition estate O S Q K J m k C n D E:=And (ArithmeticJointEnvironment.environment O K J m Zero k C n D E)
 (And (ArithmeticFusedSpineImages.images K k E) (old O S Q K m k C n D E)).
Definition bounds O W N m k C n E A u X:=And (ArithmeticFusedSpineExtension.support W N m) (And (conditions O)
 (And (Le (syntax_bound O) m) (And (Le (ArithmeticScopeCarrier.scope_limit (syntax_bound O)) (syntax_bound (src W)))
 (And (Le (ArithmeticFusedMixedTelescope.get_limit m) (worker_bound (src W))) (And (Le n m) (And (Le (Succ k) m)
 (And (Le (ext E u) m) (And (Le X m) (Le (ArithmeticFusedDataEnvironment.context_limit (Succ k) (ext C A)) (syntax_bound O)))))))))).
Definition source_context G O k C t T (M:derives G (conditions O)) (P:derives G (Le (ArithmeticFusedDataEnvironment.context_limit k C) (syntax_bound O))) (H:derives G (ty O k C t T)):derives G (context O k C).
Proof.
 pose proof (ArithmeticTypingContext.typing_context G _ _ _ _ k C t T (normal_model _ _ M) H) as wf.
 apply (ArithmeticFusedSpineVariableResult.original G (ArithmeticFusedDataEnvironment.context_limit k C));intros L g mv U MU.
 pose proof (mv _ M) as mm;rewrite conditions_rename in mm. pose proof (mv _ P) as pp;cbn [rename_formula] in pp;
 rewrite ArithmeticFusedDataEnvironment.context_limit_rename in pp. change (derives G (ArithmeticFusedWorkerRow.wf O k C)) in wf. pose proof (mv _ wf) as ww;unfold ArithmeticFusedWorkerRow.wf in ww;rewrite ArithmeticCheckerFacts.fact_rename in ww.
 unfold context;rewrite ArithmeticCheckerFacts.fact_rename;rewrite ArithmeticFusedDataEnvironment.context_limit_rename in MU.
 eapply (ArithmeticModelCarrier.original_fact L _ _ U _ Context [rename_term g k;rename_term g C]);[exact pp|exact MU|exact (original_model _ _ mm)|].
 exact (ArithmeticFusedSpineVariableResult.compact_context L (rename_parameters g O) (rename_term g k)(rename_term g C) U mm ww MU).
Qed.
Section Generated.
Variables (G:list formula) (O S N:parameters) (a:nat->term) (P:ArithmeticFusedFutureWorldEnvironment.parameters) (W:ArithmeticWorkerConstructionSetup.parameters)
 (k C A E t T u V m w R N0 J I body B:term) (S0:ArithmeticTypingOffsetParameters.parameters).
Let b:=locals a k C A.
Let F:=layout O S b.
Let P0:=image_root b P.
Let W0:=with_compact W w R N0 J I.
Variables (Id:ArithmeticIdentityReplaceSetup.parameters)(Prev:parameters)(z lifted v Z pt pT r:term).
Let K:=compact w R N0 J I.
Let d:=ArithmeticFusedFlatRequest.maximum m z E.
Let f:=fields k (ext C A)(a 6)(a 7) E lifted u d body B v Z.
Theorem advance (M:ready G F) (H:supplied G O S b)
 (MI:derives G (ArithmeticFusedFutureWorldEnvironment.initial P0)) (U:derives G (ArithmeticFusedFutureComputedEntry.joined P0 t T u V))
 (C0:derives G (ArithmeticFusedFutureZeroImage.crossing P0 W0)) (JV:derives G (ArithmeticFusedFutureZeroImage.shared (target_offset b) (high P0)))
 (ORIG:derives G (ArithmeticFusedReturnedOrigin.origin O (high P0) k C (a 6)(a 7) pt pT r V Z))
 (LOW:derives G (Le r (Succ Zero)))
 (EV:derives G (estate O S0 (target_offset b) K (high P0) m k C (a 6)(a 7) E))
 (B0:derives G (bounds O W0 N m k C (a 6) E A u V))
 (hist:derives G (ArithmeticFusedSpineReplay.history O K Prev z (a 6) k C E pt pT (lam V v)(pi V Z)))
 (pr:derives G (conditions Prev)) (sh:derives G (ArithmeticSupportedLiftResult.shifted K E lifted))
 (ft:derives G (ArithmeticFusedSpineOrigin.fields O K k C (a 6) E lifted pt pT v V Z A body B))
 (chg:derives G (ArithmeticFusedFlatRequest.charge Id W0 O (terminal F) N m z k (a 6) E u pt pT))
 (MK:derives G (ArithmeticTypedModelSyntax.point w R N0 J I))
 (LG:derives G (Le (ArithmeticNumericEnvelopes.ambient (ArithmeticFusedZeroInitialFrame.log_start w (ext C A) (a 7))) (a 1)))
 (BC:derives G (Le (ArithmeticTypedModelSyntax.model_limit w) (a 0))) (RES:derives G (Le (ArithmeticFusedZeroBinderBudget.seed (a 3) (a 2)) w))
 (BK:derives G (Le (Succ k) (a 3))) (BN:derives G (Le (a 6) (a 3))) (BE:derives G (Le (ext E u) (a 3))) (BL:derives G (Le m w))
 (storage:forall x,In x [R;N0;J;I]->derives G (Le x (box F)))
 (cost:derives G (ArithmeticFusedFlatCall.cover (destination F) N (width F) f V)) 
 (R0:derives G (ArithmeticFusedSpineReplay.resources O K (terminal F)(ArithmeticFusedFlatHistory.visible O m))):
 derives G (And (estate O (source_offset b) (target_offset b) K (high P0) m (Succ k) (ext C A) (a 6)(a 7)(ext E u))
 (ArithmeticFusedFlatRated.result O K F N f V r)).
Proof.
 pose proof (ArithmeticFusedFlatGrades.inherited G O (high P0) k C (a 6)(a 7) A B V Z r pt pT ORIG ltac:(get ft) LOW) as gr.
 pose proof (ArithmeticFusedFlatRated.classified G O (high P0) k C (a 6)(a 7) A B V Z r gr) as cl.
 assert (ty0:derives G (ty O (Succ k)(ext C A) body B)) by (get ft).
 assert (no:derives G (nf O (Succ k) body)) by (get ft).
 assert (ctx:derives G (context O (Succ k)(ext C A))) by (eapply source_context;[get B0|get B0|exact ty0]).
 assert (old0:derives G (old O S0 (target_offset b) K m k C (a 6)(a 7) E)) by (get EV).
 assert (Y:derives G (ArithmeticFusedFutureZeroImage.prior O W0 N (high P0) m k C (a 6)(a 7) E A u V)).
 { unfold ArithmeticFusedFutureZeroImage.prior;do 12 (apply and_intro;[first [exact ctx|get EV|get B0]|]);get ft. }
 pose proof (ArithmeticFusedFutureZeroImage.before G P0 O W0 N m k C E A t T u V MI U Y C0 cl) as nx.
 pose proof (ArithmeticFusedFlatRequest.prepare G Id W0 O (terminal F) N (high P0) Prev m z k C (a 6)(a 7) E lifted A u V pt pT v Z body B chg nx hist pr sh ft) as cmp.
 pose proof (ArithmeticFusedMixedTelescope.append _ O W0 N (high P0) m k C (a 6)(a 7) E A u V nx) as ex.
 pose proof (ArithmeticFusedFutureZeroAppend.computed G P0 O W0 N S0 (source_offset b) m k C E A t T u V MI U Y C0 JV cl old0) as sup.
 apply and_intro;[unfold estate;apply and_intro;[get ex|apply and_intro;[get ex|get sup]]|].
 pose proof (ArithmeticFusedFutureWorker.initialize G O S b M H w R N0 J I m (ext E u) MK LG BC RES BK BN BE BL sup) as st.
 pose (v0:=ArithmeticFusedZeroInitialFrame.fields K (ext C A) m (a 6)(a 7)(ext E u)).
 assert (fr:ArithmeticFusedReturnedOrigin.frame G O S b v0 (Succ k)(ext C A)).
 { constructor;[exact M|exact H| |exact st].
   apply (ArithmeticFusedZeroInitialFrame.bounded_fields G O S b H v0 (Succ k)(ext C A) st).
   intros i lo hi;destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];try lia;apply storage;cbn [In ArithmeticFusedZeroInitialFrame.fields v0];auto. }
 eapply (ArithmeticFusedFlatRated.apply_at G O S b v0 K (high P0) N f m C A Z r V fr);try reflexivity.
 - exact gr.
 - pose proof (and_left _ _ _ ex) as env;pose proof (and_left _ _ _ env) as scope;pose proof (and_left _ _ _ (and_right _ _ _ env)) as nenv.
   unfold ArithmeticFusedFlatHistory.base;apply and_intro;[exact ty0|apply and_intro;[exact no|apply and_intro;[apply and_intro;[exact scope|exact nenv]|]]].
   apply and_intro;[eapply and_right;exact ex|]. do 2 (apply and_intro;[get Y|]);get Y.
 - exact R0.
 - exact cost.
 - eapply (ArithmeticFusedFlatFuture.pair G Id W0 O F N K f cmp).
   exact (ArithmeticFusedZeroTotality.total G O S b M H v0 (Succ k)(ext C A) body B (ArithmeticFusedReturnedOrigin.bounded fr) ty0
     (ArithmeticFusedZeroInitialFrame.normalized G O S b M _ _ no) st).
Qed.
End Generated.
End ArithmeticFusedFlatTransition.
Print Assumptions ArithmeticFusedFlatTransition.advance.
