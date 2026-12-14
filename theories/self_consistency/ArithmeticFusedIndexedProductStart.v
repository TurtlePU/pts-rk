(** Build the two shape observers from scope and the code of the actual
    domain. Both are retained for the whole dependent product path. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticTermNodesBounds ArithmeticTermNodesProgram ArithmeticBoundedTermNodes
 ArithmeticWorkerBodySortCodeSyntax ArithmeticWorkerBodySortSeed ArithmeticWorkerBodySortSupport ArithmeticWorkerBodyRankOneResult
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier ArithmeticDomainSyntax ArithmeticFusedPathAnnotation ArithmeticFusedFutureGuardedWorld ArithmeticFusedInsertionPaths
 ArithmeticFusedPathClosure ArithmeticFusedGradedLookup ArithmeticFusedGradedPaths ArithmeticFusedJointPathLambda
 ArithmeticFusedIndexedProductPath ArithmeticFusedZeroFrameWitnesses ArithmeticFormulaActions.
Module ArithmeticFusedIndexedProductStart.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module C:=ArithmeticOffsetShiftCoherenceSetup.ArithmeticOffsetShiftCoherenceSetup.
Module A:=ArithmeticFusedPathAnnotation.ArithmeticFusedPathAnnotation.
Module B:=ArithmeticWorkerBodyRankOneResult.ArithmeticWorkerBodyRankOneResult.
Module N:=ArithmeticTermNodesProgram.ArithmeticTermNodesProgram.
Module S0:=ArithmeticWorkerBodySortSupport.ArithmeticWorkerBodySortSupport.
Module T:=ArithmeticFusedJointPathLambda.ArithmeticFusedJointPathLambda.
Module H:=ArithmeticFusedInsertionPaths.ArithmeticFusedInsertionPaths.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Local Abbreviation rn:=rename_term. Local Abbreviation node:=H.node.
Local Abbreviation ext:=(binary GExtend). Local Abbreviation pi:=(binary TPi). Local Abbreviation sort:=(unary TSort).
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation big q:=(C.completion_bound (ArithmeticOffsetSubstitutionSetup.coherence (Q.substitutions q))).
Definition node_size q w:=Add (ArithmeticTermNodesBounds.limit (Q.scope_bound q)) (N.query (big q) (B.mass w)).
Definition sort_size q w:=Add (S0.query (B.ceiling w) (B.ceiling w)) (S0.query (B.ceiling w) (big q)).
Lemma node_size_ren q w f:rn f (node_size q w)=node_size (Q.rename_parameters f q) (rn f w).
Proof. unfold node_size,N.query;cbn [rename_term];rewrite ArithmeticTermNodesBounds.limit_rename,ArithmeticCallSyntax.invoke_rename;cbn [map];rewrite B.mass_rename;reflexivity. Qed.
Lemma sort_size_ren q w f:rn f (sort_size q w)=sort_size (Q.rename_parameters f q) (rn f w).
Proof. unfold sort_size,S0.query;cbn [rename_term];rewrite !ArithmeticCallSyntax.invoke_rename;cbn [map];rewrite B.ceiling_rename;reflexivity. Qed.
Definition shape G q w n u nt st (mq:derives G (ArithmeticTypingOffsetSetup.conditions q))
 (mn:derives G (N.model (node_size q w) nt)) (ms:derives G (S0.model (sort_size q w) st))
 (nf:derives G (A.normal q n u)) (bn:derives G (Le n w)) (bu:derives G (Le u w)):
 derives G (And (A.models q w (node_size q w) nt (sort_size q w) st) (A.state q w (node_size q w) nt (sort_size q w) st n u)).
Proof.
 pose proof (ArithmeticTypingOffsetModels.scope_original G q mq) as syntax.
 pose proof (ArithmeticTypingOffsetCarrier.normal_subject G q n u mq nf) as sc.
 assert (bm:derives G (Le w (B.mass w))) by (eapply transitive;[apply successor_right,reflexive|apply B.image_mass]).
 assert (cn:derives G (ArithmeticBoundedTermNodes.entry (node_size q w) nt (B.mass w) u)) by
 (eapply (B.input_count G (Q.scope_bound q) (Q.scope_table q) _ _ n u);[exact syntax|exact mn|apply ArithmeticAdditionCancellation.extend_right|exact sc|eapply transitive;[exact bu|exact bm]]).
 assert (sp:derives G (S0.fact (sort_size q w) st (B.ceiling w) u)) by
 (eapply (ArithmeticWorkerBodySortSeed.seed G (Q.scope_bound q) (Q.scope_table q));[exact syntax|exact ms|apply ArithmeticAdditionCancellation.extend_right|
 eapply transitive;[exact bu|eapply transitive;[exact bm|apply ArithmeticDigitBounds.extend_left]]|exact sc]).
 apply and_intro;[unfold A.models;apply and_intro;[exact mn|apply and_intro;[apply ArithmeticDigitBounds.extend_left|apply and_intro;[exact ms|apply ArithmeticDigitBounds.extend_left]]]|].
 apply and_intro;[exact nf|apply and_intro;[apply and_intro;assumption|]].
 eapply (B.price G (Q.scope_bound q) (Q.scope_table q) (node_size q w) nt (sort_size q w) st w n u);[apply and_intro;[exact syntax|apply and_intro;[exact mn|exact ms]]|exact sc|exact sp|exact cn|exact bn].
Defined.
Definition with_tables G q w n u Goal (mq:derives G (ArithmeticTypingOffsetSetup.conditions q))
 (nf:derives G (A.normal q n u)) (bn:derives G (Le n w)) (bu:derives G (Le u w))
 (next:forall J f,move G J f->forall nt st,
 derives J (And (A.models (Q.rename_parameters f q) (rn f w) (rn f (node_size q w)) nt (rn f (sort_size q w)) st)
  (A.state (Q.rename_parameters f q) (rn f w) (rn f (node_size q w)) nt (rn f (sort_size q w)) st (rn f n) (rn f u)))->
 derives J (rename_formula f Goal)):derives G Goal.
Proof.
 eapply ex_elim;[exact (N.exists_model G (node_size q w))|].
 match goal with |- derives (?a::?J) _ => pose proof (and_right _ _ _ (here J a)) as mn;pose proof (S0.exists_model (a::J) (shift_term (sort_size q w))) as choose end.
 eapply ex_elim;[exact choose|].
 pose (f:=fun i=>S (S i)). match goal with |- derives (?h::?J) _=>
 assert (mv:move G (h::J) f) by (intros F a;pose proof (renaming _ _ S (renaming _ _ S a)) as fresh;
 rewrite ArithmeticDomainSyntax.rename_formula_comp in fresh;do 2 apply under;exact fresh);
 pose proof (and_right _ _ _ (here J h)) as ms end.
 unfold shift_formula at 1;fold (shift_formula Goal);unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply (next _ f mv (Var 1) (Var 0));rewrite node_size_ren,sort_size_ren.
 pose proof (mv _ mq) as m;rewrite ArithmeticTypingOffsetSetup.conditions_rename in m.
 pose proof (mv _ nf) as dr;unfold A.normal in dr;rewrite fact_rename in dr.
 eapply shape;[exact m| | |exact dr|exact (mv _ bn)|exact (mv _ bu)].
 - pose proof (renaming _ _ S mn) as h;rewrite N.model_rename in h;apply under.
   rewrite <-node_size_ren. unfold f;rewrite <-ArithmeticEquality.rename_term_comp;exact h.
 - rewrite <-sort_size_ren. unfold f;rewrite <-ArithmeticEquality.rename_term_comp;exact ms.
Defined.
Definition start G p n D A0 B0 b c (q:=W.core (T.world p)) (seed:=T.seed p) (g:=T.grade p)
 (ann:T.ann p=node Zero n D A0 (sort (T.rank p))) (child:T.child p=node Zero (Succ n) (ext D A0) B0 (sort b))
 (nf:derives G (A.state q (T.width0 p) (T.nodes p) (T.nt p) (T.supp p) (T.st p) n A0))
 (src:derives G (ArithmeticFusedGradedLookup.state q seed g n D))
 (dst:derives G (ArithmeticFusedGradedLookup.state q seed (Succ g) (Succ n) (ext D A0)))
 (bf:derives G (Le (T.ann p) (H.limit (T.world p)))) (bz:derives G (Le (T.child p) (H.limit (T.world p))))
 (ba:derives G (Le A0 (Q.offset_bound q))) (bb:derives G (Le B0 (Q.offset_bound q))):
 derives G (ArithmeticFusedIndexedProductPath.motive p n b c Zero n D (pi A0 B0) (sort c)).
Proof.
 apply and_intro;[apply symmetry,arithmetic,addition_zero|]. apply ArithmeticFusedIndexedProductPath.pack;[exact ba|exact bb|].
 apply and_intro;[exact nf|apply and_intro;[|apply and_intro;[exact src|apply and_intro;[exact dst|]]]].
 - rewrite <-ann;apply ArithmeticFusedPathClosure.identity,bf.
 - rewrite <-child;apply ArithmeticFusedPathClosure.identity,bz.
Defined.
End ArithmeticFusedIndexedProductStart.
Print Assumptions ArithmeticFusedIndexedProductStart.with_tables.
Print Assumptions ArithmeticFusedIndexedProductStart.start.
