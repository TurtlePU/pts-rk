(** A successful rank-one simultaneous replacement has a fixed data-only
    code cap, including after binder lifting. The environment may contain
    arbitrarily many functional values. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticExponentLaws ArithmeticMultiplicationLaws ArithmeticCallBounds
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticRelativeHornCases
 ArithmeticRelativeHornSyntax ArithmeticFactTransport ArithmeticRawExponentBudget ArithmeticNumericEnvelopes ArithmeticPairEnvelope ArithmeticCallEnvelope
 ArithmeticCallSyntax ArithmeticRawReplacementProgram ArithmeticEnvironmentInvariantProgram ArithmeticEnvironmentNodesProgram ArithmeticShiftNodesSyntax ArithmeticBoundedTermNodes ArithmeticEnvironmentNodesSetup ArithmeticTermNodesSyntax ArithmeticTermNodesBounds ArithmeticTermNodesProgram ArithmeticTermNodesTotality
 ArithmeticWorkerBodyRankOneWeight ArithmeticWorkerBodyRankOneSyntax ArithmeticWorkerBodyRankOneCounts ArithmeticWorkerBodyRankOne ArithmeticWorkerBodyIdentityCounts
 ArithmeticWorkerBodySortWorkerSyntax ArithmeticWorkerBodySortSetup ArithmeticWorkerBodySortSupport ArithmeticWorkerBodySortCodeSyntax ArithmeticWorkerBodySortCode
 ArithmeticWorkerBodySortSeed ArithmeticWorkerBodySortPreservation ArithmeticWorkerBodyZeroProjection ArithmeticTreeCodes ArithmeticTermTowerBounds ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerBodyRankOneResult ArithmeticFusedRankOneSortEntries ArithmeticScopedEnvironmentList
 ArithmeticScopedEnvironmentListSyntax ArithmeticInitialEnvironmentNodesSyntax ArithmeticReplacementCodeSetup.
Module ArithmeticFusedRankOneReplaceBound.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentNodesSetup.ArithmeticEnvironmentNodesSetup
 ArithmeticWorkerBodyRankOneCounts.ArithmeticWorkerBodyRankOneCounts.
Import ArithmeticWorkerBodyRankOneResult.ArithmeticWorkerBodyRankOneResult.
Definition input S R W H w n k E t v:=And (ArithmeticCheckerFacts.model S R (Succ S))
 (And (ArithmeticHereditaryFacts.model W R (Succ S) H (Succ W))
 (And (ArithmeticCheckerFacts.fact R (Succ S) Scope [k;t]) (And (ArithmeticCheckerFacts.fact R (Succ S) Scope [n;v])
 (And (ArithmeticHereditaryFacts.fact H (Succ W) EnvScope [n;k;E])
 (And (Le n w) (And (Le E w) (And (Le t w) (ArithmeticHereditaryFacts.fact H (Succ W) Replace [Succ Zero;n;E;t;v])))))))).
Lemma input_ren S R W H w n k E t v f:rename_formula f (input S R W H w n k E t v)=input (rename_term f S) (rename_term f R) (rename_term f W)
 (rename_term f H) (rename_term f w) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f t) (rename_term f v).
Proof. unfold input;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArithmeticHereditaryFacts.model_rename,!ArithmeticCheckerFacts.fact_rename,
 !ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Definition shape_from_models G S R W H w n k E t v D C N A V T F X
 (start:derives G (input S R W H w n k E t v))
 (raw:derives G (ArithmeticRawReplacementProgram.model W R (Succ S) D (Succ W)))
 (node:derives G (ArithmeticTermNodesProgram.model C N))
 (list:derives G (ArithmeticEnvironmentNodesProgram.model (count_lists W w) C N A))
 (sup:derives G (ArithmeticWorkerBodySortSupport.model V T))
 (entries:derives G (ArithmeticEnvironmentInvariantProgram.model Context V T (Succ V) F (Succ V)))
 (scope_list:derives G (ArithmeticEnvironmentInvariantProgram.model Scope W R (Succ S) X (Succ W)))
 (node_room:derives G (Le (nodes S W w) C))
 (support_room:derives G (Le (supports W w) V)) :
 derives G (And (ArithmeticWorkerBodySortSupport.fact V T (ceiling w) v)
   (ArithmeticBoundedTermNodes.entry C N (mass w) v)).
Proof.
 pose (P:=EnvironmentNodeParameters S R W D C N (count_lists W w) A (mass w)).
 pose (Q:=ArithmeticWorkerBodySortSetup.SupportParameters S R W V T V F (ceiling w)).
 assert (CM:derives G (conditions P)).
 { apply and_intro;[select_from start|apply and_intro;[exact raw|apply and_intro;[exact node|apply and_intro;[exact list|]]]].
   apply and_intro;[apply reflexive|apply and_intro;[eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact node_room]|apply ArithmeticWorkerBodyRankOneWeight.positive]]. }
 assert (sortroom:derives G (Le (ArithmeticWorkerBodySortSupport.query (ceiling w) W) V)).
 { eapply transitive;[|exact support_room];apply ArithmeticShiftNodesSyntax.query_monotone;[apply reflexive|apply ArithmeticAdditionCancellation.extend_right]. }
 assert (SM:derives G (ArithmeticWorkerBodySortSetup.conditions Q)).
 { apply and_intro;[select_from start|apply and_intro;[exact sup|apply and_intro;[exact entries|apply and_intro;exact sortroom]]]. }
 assert (seedroom:derives G (Le (ArithmeticWorkerBodySortSupport.query (ceiling w) (ceiling w)) V)).
 { eapply transitive;[|exact support_room];apply ArithmeticShiftNodesSyntax.query_monotone;[apply reflexive|apply ArithmeticDigitBounds.extend_left]. }
 assert (small:derives G (Le w (ceiling w))) by (eapply transitive;[apply successor_right,reflexive|apply ArithmeticAdditionCancellation.extend_right]).
 pose (Z:=EnvironmentNodeParameters S R W H C N (count_lists W w) A (Succ w)).
 assert (LM:derives G (ArithmeticScopedEnvironmentListSyntax.models Z X)) by (apply and_intro;[select_from start|exact scope_list]).
 assert (IM:derives G (ArithmeticInitialEnvironmentNodesSyntax.models (ArithmeticReplacementCodeSetup.worker Z X))).
 { apply and_intro;[select_from start|apply and_intro;[exact node|apply and_intro;[exact scope_list|apply and_intro;[exact list|]]]].
   apply and_intro;[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact node_room]|apply ArithmeticShiftNodesSyntax.query_monotone;[apply image_mass|apply reflexive]]. }
 pose proof (ArithmeticScopedEnvironmentList.forget_length G Z X E n k LM ltac:(select_from start)) as ES.
 pose proof (ArithmeticScopedEnvironmentList.initialize G Z X E n k LM IM ltac:(select_from start) ltac:(apply successor_right;select_from start)) as EC.
 assert (SM0:derives G (ArithmeticFusedRankOneSortEntries.models Q X)) by (apply and_intro;[exact SM|apply and_intro;assumption]).
 pose proof (ArithmeticFusedRankOneSortEntries.initial G Q X n E SM0 ES ltac:(eapply transitive;[select_from start|exact small])) as EL.
 apply and_intro.
 - apply (ArithmeticWorkerBodySortPreservation.replace _ Q H (Succ Zero) n E t v);[exact SM|select_from start|select_from start| |exact EL].
   eapply (ArithmeticWorkerBodySortSeed.seed _ S R _ _ _ t k);[select_from start|exact sup|exact seedroom|eapply transitive;[select_from start|exact small]|select_from start].
 - assert (WB:derives G (Le (ArithmeticWorkerBodyRankOneWeight.weight (Succ w) t) (mass w))) by
   (apply ArithmeticWorkerBodyRankOneWeight.monotone,successor_right;select_from start).
   eapply ArithmeticBoundedTermNodes.enlarge;[exact WB|].
   eapply (ArithmeticWorkerBodyRankOne.bound G P H (Succ w) n E t v);[exact CM|select_from start|apply ArithmeticRawExponentBudget.successor_positive|apply image_mass|exact EC|exact WB|select_from start].
Defined.
Definition from_models G S R W H w n k E t v D N A T F X
 (start:derives G (input S R W H w n k E t v))
 (raw:derives G (ArithmeticRawReplacementProgram.model W R (Succ S) D (Succ W)))
 (node:derives G (ArithmeticTermNodesProgram.model (nodes S W w) N))
 (list:derives G (ArithmeticEnvironmentNodesProgram.model (count_lists W w) (nodes S W w) N A))
 (sup:derives G (ArithmeticWorkerBodySortSupport.model (supports W w) T))
 (entries:derives G (ArithmeticEnvironmentInvariantProgram.model Context (supports W w) T (Succ (supports W w)) F (Succ (supports W w))))
 (scope_list:derives G (ArithmeticEnvironmentInvariantProgram.model Scope W R (Succ S) X (Succ W))) :
 derives G (Le v (code w)).
Proof.
 pose proof (shape_from_models G S R W H w n k E t v D (nodes S W w) N A (supports W w) T F X
   start raw node list sup entries scope_list (reflexive _ _) (reflexive _ _)) as shape.
 eapply (price G S R (nodes S W w) N (supports W w) T);
 [apply and_intro;[select_from start|apply and_intro;assumption]|select_from start
 |exact (and_left _ _ _ shape)|exact (and_right _ _ _ shape)|select_from start].
Defined.
Definition with_entries G S R W H w n k E t v D N A T F
 (start:derives G (input S R W H w n k E t v))
 (raw:derives G (ArithmeticRawReplacementProgram.model W R (Succ S) D (Succ W)))
 (node:derives G (ArithmeticTermNodesProgram.model (nodes S W w) N))
 (list:derives G (ArithmeticEnvironmentNodesProgram.model (count_lists W w) (nodes S W w) N A))
 (sup:derives G (ArithmeticWorkerBodySortSupport.model (supports W w) T))
 (entries:derives G (ArithmeticEnvironmentInvariantProgram.model Context (supports W w) T (Succ (supports W w)) F (Succ (supports W w))))
 : derives G (Le v (code w)).
Proof.
 pose proof (renaming _ _ Datatypes.S start) as PS;rewrite input_ren in PS.
 pose proof (renaming _ _ Datatypes.S raw) as Praw;rewrite ArithmeticRawReplacementProgram.model_rename in Praw.
 pose proof (renaming _ _ Datatypes.S node) as Pnode;rewrite ArithmeticTermNodesProgram.model_rename,nodes_rename in Pnode.
 pose proof (renaming _ _ Datatypes.S list) as Plist;rewrite ArithmeticEnvironmentNodesProgram.model_rename,lists_rename,nodes_rename in Plist.
 pose proof (renaming _ _ Datatypes.S sup) as Psup;rewrite ArithmeticWorkerBodySortSupport.model_rename,supports_rename in Psup.
 pose proof (renaming _ _ Datatypes.S entries) as PE;rewrite ArithmeticEnvironmentInvariantProgram.model_rename,supports_rename in PE.
 eapply ex_elim;[exact (ArithmeticEnvironmentInvariantProgram.exists_model G Scope W R (Succ S) (Succ W))|];unfold shift_formula;cbn [rename_formula];rewrite code_rename.
 eapply (from_models _ (shift_term S) (shift_term R) (shift_term W) (shift_term H) (shift_term w) (shift_term n) (shift_term k) (shift_term E) (shift_term t) (shift_term v) (shift_term D) (shift_term N) (shift_term A) (shift_term T) (shift_term F) (Var 0));[relax PS|relax Praw|relax Pnode|relax Plist|relax Psup|relax PE|eapply and_right;apply here].
Defined.
Definition with_support G S R W H w n k E t v D N A T
 (start:derives G (input S R W H w n k E t v))
 (raw:derives G (ArithmeticRawReplacementProgram.model W R (Succ S) D (Succ W)))
 (node:derives G (ArithmeticTermNodesProgram.model (nodes S W w) N))
 (list:derives G (ArithmeticEnvironmentNodesProgram.model (count_lists W w) (nodes S W w) N A))
 (sup:derives G (ArithmeticWorkerBodySortSupport.model (supports W w) T))
 : derives G (Le v (code w)).
Proof.
 pose proof (renaming _ _ Datatypes.S start) as PS;rewrite input_ren in PS.
 pose proof (renaming _ _ Datatypes.S raw) as Praw;rewrite ArithmeticRawReplacementProgram.model_rename in Praw.
 pose proof (renaming _ _ Datatypes.S node) as Pnode;rewrite ArithmeticTermNodesProgram.model_rename,nodes_rename in Pnode.
 pose proof (renaming _ _ Datatypes.S list) as Plist;rewrite ArithmeticEnvironmentNodesProgram.model_rename,lists_rename,nodes_rename in Plist.
 pose proof (renaming _ _ Datatypes.S sup) as Psup;rewrite ArithmeticWorkerBodySortSupport.model_rename,supports_rename in Psup.
 eapply ex_elim;[exact (ArithmeticEnvironmentInvariantProgram.exists_model G Context (supports W w) T (Succ (supports W w)) (Succ (supports W w)))|];unfold shift_formula;cbn [rename_formula];rewrite code_rename.
 eapply (with_entries _ (shift_term S) (shift_term R) (shift_term W) (shift_term H) (shift_term w) (shift_term n) (shift_term k) (shift_term E) (shift_term t) (shift_term v) (shift_term D) (shift_term N) (shift_term A) (shift_term T) (Var 0));[relax PS|relax Praw|relax Pnode|relax Plist|relax Psup|eapply and_right;apply here].
Defined.
Definition with_count_lists G S R W H w n k E t v D N A
 (start:derives G (input S R W H w n k E t v))
 (raw:derives G (ArithmeticRawReplacementProgram.model W R (Succ S) D (Succ W)))
 (node:derives G (ArithmeticTermNodesProgram.model (nodes S W w) N))
 (list:derives G (ArithmeticEnvironmentNodesProgram.model (count_lists W w) (nodes S W w) N A))
 : derives G (Le v (code w)).
Proof.
 pose proof (renaming _ _ Datatypes.S start) as PS;rewrite input_ren in PS.
 pose proof (renaming _ _ Datatypes.S raw) as Praw;rewrite ArithmeticRawReplacementProgram.model_rename in Praw.
 pose proof (renaming _ _ Datatypes.S node) as Pnode;rewrite ArithmeticTermNodesProgram.model_rename,nodes_rename in Pnode.
 pose proof (renaming _ _ Datatypes.S list) as Plist;rewrite ArithmeticEnvironmentNodesProgram.model_rename,lists_rename,nodes_rename in Plist.
 eapply ex_elim;[exact (ArithmeticWorkerBodySortSupport.exists_model G (supports W w))|];unfold shift_formula;cbn [rename_formula];rewrite code_rename.
 eapply (with_support _ (shift_term S) (shift_term R) (shift_term W) (shift_term H) (shift_term w) (shift_term n) (shift_term k) (shift_term E) (shift_term t) (shift_term v) (shift_term D) (shift_term N) (shift_term A) (Var 0));[relax PS|relax Praw|relax Pnode|relax Plist|eapply and_right;apply here].
Defined.
Definition with_nodes G S R W H w n k E t v D N
 (start:derives G (input S R W H w n k E t v))
 (raw:derives G (ArithmeticRawReplacementProgram.model W R (Succ S) D (Succ W)))
 (node:derives G (ArithmeticTermNodesProgram.model (nodes S W w) N))
 : derives G (Le v (code w)).
Proof.
 pose proof (renaming _ _ Datatypes.S start) as PS;rewrite input_ren in PS.
 pose proof (renaming _ _ Datatypes.S raw) as Praw;rewrite ArithmeticRawReplacementProgram.model_rename in Praw.
 pose proof (renaming _ _ Datatypes.S node) as Pnode;rewrite ArithmeticTermNodesProgram.model_rename,nodes_rename in Pnode.
 eapply ex_elim;[exact (ArithmeticEnvironmentNodesProgram.exists_model G (count_lists W w) (nodes S W w) N)|];unfold shift_formula;cbn [rename_formula];rewrite code_rename.
 eapply (with_count_lists _ (shift_term S) (shift_term R) (shift_term W) (shift_term H) (shift_term w) (shift_term n) (shift_term k) (shift_term E) (shift_term t) (shift_term v) (shift_term D) (shift_term N) (Var 0));[relax PS|relax Praw|relax Pnode|eapply and_right;apply here].
Defined.
Definition with_raw G S R W H w n k E t v D
 (start:derives G (input S R W H w n k E t v))
 (raw:derives G (ArithmeticRawReplacementProgram.model W R (Succ S) D (Succ W)))
 : derives G (Le v (code w)).
Proof.
 pose proof (renaming _ _ Datatypes.S start) as PS;rewrite input_ren in PS.
 pose proof (renaming _ _ Datatypes.S raw) as Praw;rewrite ArithmeticRawReplacementProgram.model_rename in Praw.
 eapply ex_elim;[exact (ArithmeticTermNodesProgram.exists_model G (nodes S W w))|];unfold shift_formula;cbn [rename_formula];rewrite code_rename.
 eapply (with_nodes _ (shift_term S) (shift_term R) (shift_term W) (shift_term H) (shift_term w) (shift_term n) (shift_term k) (shift_term E) (shift_term t) (shift_term v) (shift_term D) (Var 0));[relax PS|relax Praw|eapply and_right;apply here].
Defined.
Definition bound G S R W H w n k E t v 
 (start:derives G (input S R W H w n k E t v))
 : derives G (Le v (code w)).
Proof.
 pose proof (renaming _ _ Datatypes.S start) as PS;rewrite input_ren in PS.
 eapply ex_elim;[exact (ArithmeticRawReplacementProgram.exists_model G W R (Succ S) (Succ W))|];unfold shift_formula;cbn [rename_formula];rewrite code_rename.
 eapply (with_raw _ (shift_term S) (shift_term R) (shift_term W) (shift_term H) (shift_term w) (shift_term n) (shift_term k) (shift_term E) (shift_term t) (shift_term v) (Var 0));[relax PS|eapply and_right;apply here].
Defined.
End ArithmeticFusedRankOneReplaceBound.
Print Assumptions ArithmeticFusedRankOneReplaceBound.bound.
