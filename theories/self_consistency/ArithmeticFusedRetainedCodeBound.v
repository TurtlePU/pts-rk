(** The original rank-one code allowance survives a retained offset.
    Structural mass and sort payloads are carried through the actual shift;
    the final depth is charged to the same prepaid width. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions
 ArithmeticFormulaActions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticOffsetSubstitutionSetup
 ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftEnvelopes ArithmeticOffsetScope
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin
 ArithmeticTermNodesProgram ArithmeticRawReplacementProgram ArithmeticEnvironmentNodesProgram
 ArithmeticEnvironmentInvariantProgram ArithmeticWorkerBodySortSupport ArithmeticBoundedTermNodes
 ArithmeticWorkerBodyRankOneResult ArithmeticFusedRankOneReplaceBound ArithmeticOffsetShapePreservation.
Module ArithmeticFusedRetainedCodeBound.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module O:=ArithmeticOffsetShiftCoherenceSetup.ArithmeticOffsetShiftCoherenceSetup.
Module R0:=ArithmeticFusedRankOneReplaceBound.ArithmeticFusedRankOneReplaceBound.
Module B:=ArithmeticWorkerBodyRankOneResult.ArithmeticWorkerBodyRankOneResult.
Module C:=ArithmeticOffsetShapePreservation.ArithmeticOffsetShapePreservation.
Local Abbreviation coh P:=(ArithmeticOffsetSubstitutionSetup.coherence (Q.substitutions P)).
Local Abbreviation ib P:=(ArithmeticOffsetSubstitutionSetup.source_bound (Q.substitutions P)).
Local Abbreviation it P:=(ArithmeticOffsetSubstitutionSetup.source_table (Q.substitutions P)).
Local Abbreviation cb P:=(O.completion_bound (coh P)).
Local Abbreviation ct P:=(O.completion_table (coh P)).
Local Abbreviation code:=B.code.
Local Abbreviation code_rename:=B.code_rename.
Local Abbreviation count_lists:=B.count_lists.
Local Abbreviation lists_rename:=B.lists_rename.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let Z:=constr:(and_right _ _ _ H) in field Z].
Definition nodes P S W w:=Add (B.nodes S W w) (ArithmeticTermNodesProgram.query (cb P) (B.mass w)).
Definition supports P W w:=Add (B.supports W w) (ArithmeticWorkerBodySortSupport.query (B.ceiling w) (cb P)).
Lemma nodes_rename P S W w f:rename_term f (nodes P S W w)=nodes (Q.rename_parameters f P) (rename_term f S) (rename_term f W) (rename_term f w).
Proof. unfold nodes;cbn [rename_term];rewrite B.nodes_rename;
 unfold ArithmeticTermNodesProgram.query;rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma supports_rename P W w f:rename_term f (supports P W w)=supports (Q.rename_parameters f P) (rename_term f W) (rename_term f w).
Proof. unfold supports;cbn [rename_term];rewrite B.supports_rename;
 unfold ArithmeticWorkerBodySortSupport.query;rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Definition input P S R W H w n k E t v p l u:=And (R0.input S R W H w n k E t v)
 (And (ArithmeticTypingOffsetSetup.conditions P) (And (Le S (ib P))
 (And (Le (Add n p) w) (And (Le p (Q.amount P)) (And (Le l n) (ArithmeticTypingOffsetOrigin.offset P l p v u)))))).
Lemma input_ren P S R W H w n k E t v p l u f:rename_formula f (input P S R W H w n k E t v p l u)=
 input (Q.rename_parameters f P) (rename_term f S) (rename_term f R) (rename_term f W) (rename_term f H)
 (rename_term f w) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f t) (rename_term f v)
 (rename_term f p) (rename_term f l) (rename_term f u).
Proof. unfold input;cbn [rename_formula];rewrite R0.input_ren,ArithmeticTypingOffsetSetup.conditions_rename,
 ArithmeticTypingOffsetOrigin.offset_rename;reflexivity. Qed.
Definition from_models G P S R W H w n k E t v p l u D N A T F X
 (start:derives G (input P S R W H w n k E t v p l u))
 (raw:derives G (ArithmeticRawReplacementProgram.model W R (Succ S) D (Succ W)))
 (node:derives G (ArithmeticTermNodesProgram.model (nodes P S W w) N))
 (list:derives G (ArithmeticEnvironmentNodesProgram.model (count_lists W w) (nodes P S W w) N A))
 (sup:derives G (ArithmeticWorkerBodySortSupport.model (supports P W w) T))
 (entries:derives G (ArithmeticEnvironmentInvariantProgram.model Context (supports P W w) T (Succ (supports P W w)) F (Succ (supports P W w))))
 (scope_list:derives G (ArithmeticEnvironmentInvariantProgram.model Scope W R (Succ S) X (Succ W))) :
 derives G (Le u (code w)).
Proof.
 pose proof (and_left _ _ _ start) as run.
 assert (mp:derives G (ArithmeticTypingOffsetSetup.conditions P)) by (field start).
 pose proof (ArithmeticTypingOffsetModels.substitution_conditions _ _ mp) as ms.
 pose proof (ArithmeticTypingOffsetModels.coherence_conditions _ _ mp) as mc.
 pose proof (ArithmeticTypingOffsetModels.input_original _ _ mp) as mi.
 pose proof (O.completion_model _ _ mc) as mt.
 assert (sc:derives G (ArithmeticCheckerFacts.fact (it P) (Succ (ib P)) Scope [n;v])).
 { eapply ArithmeticModelCarrier.original_fact;[field start|field run|exact mi|field run]. }
 assert (bp:derives G (Le p (ib P))) by
 (eapply transitive;[field start|exact (ArithmeticTypingOffsetModels.amount_input_bound _ _ mp)]).
 pose proof (R0.shape_from_models G S R W H w n k E t v D (nodes P S W w) N A (supports P W w) T F X
 run raw node list sup entries scope_list (ArithmeticAdditionCancellation.extend_right _ _ _)
 (ArithmeticAdditionCancellation.extend_right _ _ _)) as shape.
 pose (q:=C.Parameters (coh P) (ib P) (it P) n l v (nodes P S W w) N (B.mass w) (supports P W w) T (B.ceiling w)).
 assert (mq:derives G (C.models q)).
 { unfold C.models;repeat first [exact mc|exact mi|exact node|exact sup|exact sc|field start|
   exact (ArithmeticOffsetSubstitutionSetup.offset_capacity _ _ ms)|apply ArithmeticDigitBounds.extend_left|apply and_intro]. }
 pose proof (C.preserve G q p u mq (and_intro _ _ _ (and_right _ _ _ shape) (and_left _ _ _ shape)) bp ltac:(field start)) as shifted.
 eapply (B.price G (cb P) (ct P) (nodes P S W w) N (supports P W w) T w (Add n p) u);
 [apply and_intro;[exact mt|apply and_intro;assumption]| |field shifted|field shifted|field start].
 exact (ArithmeticOffsetScope.scope_offset G (coh P) (ib P) (it P) n l p v u mc mi
 (ArithmeticOffsetSubstitutionSetup.offset_capacity _ _ ms)
 (ArithmeticOffsetSubstitutionSetup.offset_scope_capacity _ _ ms) bp ltac:(field start) sc ltac:(field start)).
Defined.
Definition with_entries G P S R W H w n k E t v p l u D N A T F
 (start:derives G (input P S R W H w n k E t v p l u))
 (raw:derives G (ArithmeticRawReplacementProgram.model W R (Succ S) D (Succ W)))
 (node:derives G (ArithmeticTermNodesProgram.model (nodes P S W w) N))
 (list:derives G (ArithmeticEnvironmentNodesProgram.model (count_lists W w) (nodes P S W w) N A))
 (sup:derives G (ArithmeticWorkerBodySortSupport.model (supports P W w) T))
 (entries:derives G (ArithmeticEnvironmentInvariantProgram.model Context (supports P W w) T (Succ (supports P W w)) F (Succ (supports P W w))))
 : derives G (Le u (code w)).
Proof.
 pose proof (renaming _ _ Datatypes.S start) as PS;rewrite input_ren in PS.
 pose proof (renaming _ _ Datatypes.S raw) as Praw;rewrite ArithmeticRawReplacementProgram.model_rename in Praw.
 pose proof (renaming _ _ Datatypes.S node) as Pnode;rewrite ArithmeticTermNodesProgram.model_rename,nodes_rename in Pnode.
 pose proof (renaming _ _ Datatypes.S list) as Plist;rewrite ArithmeticEnvironmentNodesProgram.model_rename,lists_rename,nodes_rename in Plist.
 pose proof (renaming _ _ Datatypes.S sup) as Psup;rewrite ArithmeticWorkerBodySortSupport.model_rename,supports_rename in Psup.
 pose proof (renaming _ _ Datatypes.S entries) as PE;rewrite ArithmeticEnvironmentInvariantProgram.model_rename,supports_rename in PE.
 eapply ex_elim;[exact (ArithmeticEnvironmentInvariantProgram.exists_model G Scope W R (Succ S) (Succ W))|];unfold shift_formula;cbn [rename_formula];rewrite code_rename.
 eapply (from_models _ (Q.rename_parameters Datatypes.S P) (shift_term S) (shift_term R) (shift_term W) (shift_term H) (shift_term w) (shift_term n) (shift_term k) (shift_term E) (shift_term t) (shift_term v) (shift_term p) (shift_term l) (shift_term u) (shift_term D) (shift_term N) (shift_term A) (shift_term T) (shift_term F) (Var 0));[relax PS|relax Praw|relax Pnode|relax Plist|relax Psup|relax PE|eapply and_right;apply here].
Defined.
Definition with_support G P S R W H w n k E t v p l u D N A T
 (start:derives G (input P S R W H w n k E t v p l u))
 (raw:derives G (ArithmeticRawReplacementProgram.model W R (Succ S) D (Succ W)))
 (node:derives G (ArithmeticTermNodesProgram.model (nodes P S W w) N))
 (list:derives G (ArithmeticEnvironmentNodesProgram.model (count_lists W w) (nodes P S W w) N A))
 (sup:derives G (ArithmeticWorkerBodySortSupport.model (supports P W w) T))
 : derives G (Le u (code w)).
Proof.
 pose proof (renaming _ _ Datatypes.S start) as PS;rewrite input_ren in PS.
 pose proof (renaming _ _ Datatypes.S raw) as Praw;rewrite ArithmeticRawReplacementProgram.model_rename in Praw.
 pose proof (renaming _ _ Datatypes.S node) as Pnode;rewrite ArithmeticTermNodesProgram.model_rename,nodes_rename in Pnode.
 pose proof (renaming _ _ Datatypes.S list) as Plist;rewrite ArithmeticEnvironmentNodesProgram.model_rename,lists_rename,nodes_rename in Plist.
 pose proof (renaming _ _ Datatypes.S sup) as Psup;rewrite ArithmeticWorkerBodySortSupport.model_rename,supports_rename in Psup.
 eapply ex_elim;[exact (ArithmeticEnvironmentInvariantProgram.exists_model G Context (supports P W w) T (Succ (supports P W w)) (Succ (supports P W w)))|];unfold shift_formula;cbn [rename_formula];rewrite code_rename.
 eapply (with_entries _ (Q.rename_parameters Datatypes.S P) (shift_term S) (shift_term R) (shift_term W) (shift_term H) (shift_term w) (shift_term n) (shift_term k) (shift_term E) (shift_term t) (shift_term v) (shift_term p) (shift_term l) (shift_term u) (shift_term D) (shift_term N) (shift_term A) (shift_term T) (Var 0));[relax PS|relax Praw|relax Pnode|relax Plist|relax Psup|eapply and_right;apply here].
Defined.
Definition with_count_lists G P S R W H w n k E t v p l u D N A
 (start:derives G (input P S R W H w n k E t v p l u))
 (raw:derives G (ArithmeticRawReplacementProgram.model W R (Succ S) D (Succ W)))
 (node:derives G (ArithmeticTermNodesProgram.model (nodes P S W w) N))
 (list:derives G (ArithmeticEnvironmentNodesProgram.model (count_lists W w) (nodes P S W w) N A))
 : derives G (Le u (code w)).
Proof.
 pose proof (renaming _ _ Datatypes.S start) as PS;rewrite input_ren in PS.
 pose proof (renaming _ _ Datatypes.S raw) as Praw;rewrite ArithmeticRawReplacementProgram.model_rename in Praw.
 pose proof (renaming _ _ Datatypes.S node) as Pnode;rewrite ArithmeticTermNodesProgram.model_rename,nodes_rename in Pnode.
 pose proof (renaming _ _ Datatypes.S list) as Plist;rewrite ArithmeticEnvironmentNodesProgram.model_rename,lists_rename,nodes_rename in Plist.
 eapply ex_elim;[exact (ArithmeticWorkerBodySortSupport.exists_model G (supports P W w))|];unfold shift_formula;cbn [rename_formula];rewrite code_rename.
 eapply (with_support _ (Q.rename_parameters Datatypes.S P) (shift_term S) (shift_term R) (shift_term W) (shift_term H) (shift_term w) (shift_term n) (shift_term k) (shift_term E) (shift_term t) (shift_term v) (shift_term p) (shift_term l) (shift_term u) (shift_term D) (shift_term N) (shift_term A) (Var 0));[relax PS|relax Praw|relax Pnode|relax Plist|eapply and_right;apply here].
Defined.
Definition with_nodes G P S R W H w n k E t v p l u D N
 (start:derives G (input P S R W H w n k E t v p l u))
 (raw:derives G (ArithmeticRawReplacementProgram.model W R (Succ S) D (Succ W)))
 (node:derives G (ArithmeticTermNodesProgram.model (nodes P S W w) N))
 : derives G (Le u (code w)).
Proof.
 pose proof (renaming _ _ Datatypes.S start) as PS;rewrite input_ren in PS.
 pose proof (renaming _ _ Datatypes.S raw) as Praw;rewrite ArithmeticRawReplacementProgram.model_rename in Praw.
 pose proof (renaming _ _ Datatypes.S node) as Pnode;rewrite ArithmeticTermNodesProgram.model_rename,nodes_rename in Pnode.
 eapply ex_elim;[exact (ArithmeticEnvironmentNodesProgram.exists_model G (count_lists W w) (nodes P S W w) N)|];unfold shift_formula;cbn [rename_formula];rewrite code_rename.
 eapply (with_count_lists _ (Q.rename_parameters Datatypes.S P) (shift_term S) (shift_term R) (shift_term W) (shift_term H) (shift_term w) (shift_term n) (shift_term k) (shift_term E) (shift_term t) (shift_term v) (shift_term p) (shift_term l) (shift_term u) (shift_term D) (shift_term N) (Var 0));[relax PS|relax Praw|relax Pnode|eapply and_right;apply here].
Defined.
Definition with_raw G P S R W H w n k E t v p l u D
 (start:derives G (input P S R W H w n k E t v p l u))
 (raw:derives G (ArithmeticRawReplacementProgram.model W R (Succ S) D (Succ W)))
 : derives G (Le u (code w)).
Proof.
 pose proof (renaming _ _ Datatypes.S start) as PS;rewrite input_ren in PS.
 pose proof (renaming _ _ Datatypes.S raw) as Praw;rewrite ArithmeticRawReplacementProgram.model_rename in Praw.
 eapply ex_elim;[exact (ArithmeticTermNodesProgram.exists_model G (nodes P S W w))|];unfold shift_formula;cbn [rename_formula];rewrite code_rename.
 eapply (with_nodes _ (Q.rename_parameters Datatypes.S P) (shift_term S) (shift_term R) (shift_term W) (shift_term H) (shift_term w) (shift_term n) (shift_term k) (shift_term E) (shift_term t) (shift_term v) (shift_term p) (shift_term l) (shift_term u) (shift_term D) (Var 0));[relax PS|relax Praw|eapply and_right;apply here].
Defined.
Definition bound G P S R W H w n k E t v p l u 
 (start:derives G (input P S R W H w n k E t v p l u))
 : derives G (Le u (code w)).
Proof.
 pose proof (renaming _ _ Datatypes.S start) as PS;rewrite input_ren in PS.
 eapply ex_elim;[exact (ArithmeticRawReplacementProgram.exists_model G W R (Succ S) (Succ W))|];unfold shift_formula;cbn [rename_formula];rewrite code_rename.
 eapply (with_raw _ (Q.rename_parameters Datatypes.S P) (shift_term S) (shift_term R) (shift_term W) (shift_term H) (shift_term w) (shift_term n) (shift_term k) (shift_term E) (shift_term t) (shift_term v) (shift_term p) (shift_term l) (shift_term u) (Var 0));[relax PS|eapply and_right;apply here].
Defined.
End ArithmeticFusedRetainedCodeBound.
Print Assumptions ArithmeticFusedRetainedCodeBound.bound.
