(** Extend a counted Standard prefix after an arbitrary original contextual
    beta and return to the very same four models. The count, original source
    and binder depth price the fixed common carrier throughout a history. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticStandardChainSyntax ArithmeticStandardProgram ArithmeticNormalizedFacts ArithmeticHeadPathProgram ArithmeticCheckerProgram ArithmeticConstructedStep ArithmeticConstructedStepInput ArithmeticConstructedContractSyntax ArithmeticCountedModelBounds ArithmeticStandardExtensionBounds ArithmeticStandardExtensionBudget ArithmeticTermNodesCodeBound ArithmeticStandardBoundedPrefix ArithmeticStandardRecoveryCapacity ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticProductComparison ArithmeticSuccessorDeductions ArithmeticOriginalStepProgram ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticGreedyStandardAdvance.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Import ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation common:=ArithmeticStandardChainSyntax.common.
Local Abbreviation chain:=ArithmeticStandardChainSyntax.chain.
Local Abbreviation co:=ArithmeticStandardExtensionBudget.one_step.
Local Abbreviation sf:=ArithmeticStandardProgram.fact.
Local Abbreviation bounded_prefix:=ArithmeticStandardBoundedPrefix.result.
Local Abbreviation height:=ArithmeticStandardRecoveryCapacity.fixed_height.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition result (p:nat->term) n t v k:=And (fact (p 1) (Succ(p 0)) Scope [n;v]) (bounded_prefix (p 0) (p 4) n t v k).
Lemma result_rename p n t v k f:rename_formula f (result p n t v k)=result (ren f p) (rename_term f n) (rename_term f t) (rename_term f v) (rename_term f k).
Proof. unfold result;cbn [rename_formula];rewrite fact_rename,ArithmeticStandardBoundedPrefix.result_rename;reflexivity. Qed.
Record frame G (p:nat->term) n t:Type:=Frame {
 models:derives G (common (p 0) (p 1) (p 2) (p 3) (p 4)); scoped:derives G (fact (p 1) (Succ(p 0)) Scope [n;t]);
 depth_size:derives G (Le n (p 5)); source_size:derives G (Le t (p 5)); capacity:derives G (Le (it height (p 5)) (p 0))}.
Arguments models {G p n t} _. Arguments scoped {G p n t} _. Arguments depth_size {G p n t} _. Arguments source_size {G p n t} _. Arguments capacity {G p n t} _.
Definition moved G p n t K f (m:mv G K f) (F:frame G p n t):frame K (ren f p) (rename_term f n) (rename_term f t).
Proof. destruct F as [M SC B D W];constructor;[pose proof (m _ M) as h;rewrite ArithmeticStandardChainSyntax.common_rename in h;exact h|pose proof (m _ SC) as h;rewrite fact_rename in h;exact h|exact (m _ B)|exact (m _ D)|pose proof (m _ W) as h;cbn [rename_formula] in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h]. Defined.
Local Ltac pick h:=repeat first [exact h|eapply and_left;exact h|let k:=fresh in pose proof (and_right _ _ _ h) as k;clear h;rename k into h].
Definition recover G p n t v k j B N P V R T H S (F:frame G p n t) (M:derives G (chain B N P V R T H S))
 (Input:derives G (fact R (Succ B) Scope [n;t])) (Path:derives G (sf V S n t j v))
 (J:derives G (Le j k)) (K:derives G (Le k (p 5))):derives G (result p n t v k).
Proof.
 pose proof (models F) as O;pose proof (ArithmeticStandardRecoveryCapacity.recover G B R N T P H V S (p 0) (p 1) (p 2) (p 3) (p 4) n t j v) as rf.
 assert (b:derives G (Le (ArithmeticStandardRecoveryCapacity.limit n t j) (p 0))) by (eapply transitive;[apply (ArithmeticStandardRecoveryCapacity.tower_bound G (p 5));[exact (depth_size F)|exact (source_size F)|eapply transitive;[exact J|exact K]]|exact (capacity F)]).
 specialize (rf (ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ M) (ArithmeticStandardChainSyntax.normal _ _ _ _ _ _ _ _ _ M) (ArithmeticStandardChainSyntax.head _ _ _ _ _ _ _ _ _ M) (ArithmeticStandardChainSyntax.standard _ _ _ _ _ _ _ _ _ M) Input Path (ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ O) (ArithmeticStandardChainSyntax.normal _ _ _ _ _ _ _ _ _ O) (ArithmeticStandardChainSyntax.head _ _ _ _ _ _ _ _ _ O) (ArithmeticStandardChainSyntax.standard _ _ _ _ _ _ _ _ _ O) b).
 apply and_intro;[eapply and_left;eapply and_right;exact rf|eapply ArithmeticStandardBoundedPrefix.introduce;[exact J|do 2 eapply and_right;exact rf]].
Defined.
Definition compact G p n t s v j R N H S T z (F:frame G p n t) (K:derives G (Le (co s j) (p 5)))
 (O:derives G (ArithmeticConstructedContractSyntax.point (p 0) n t j s v R N H S T z)):derives G (result p n t v (co s j)).
Proof.
 pose (B:=p 0);pose (B1:=ArithmeticStandardExtensionBounds.final_common B);pose (N1:=ArithmeticStandardExtensionBounds.final_normal B);pose (P1:=ArithmeticStandardExtensionBounds.final_path B);pose (V1:=ArithmeticStandardExtensionBounds.final_standard B).
 assert (M:derives G (chain B1 N1 P1 V1 R N H S)) by (unfold chain;repeat apply and_intro;pick O).
 assert (Sc:derives G (fact R (Succ B1) Scope [n;t])).
 { eapply (ArithmeticModelCarrier.original_fact G B B1 (p 1) R);[eapply transitive;[apply ArithmeticCountedModelBounds.raw_source|apply ArithmeticStandardExtensionBounds.common_raw]|exact (ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ (models F))|exact (ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ M)|exact (scoped F)]. }
 assert (Z:derives G (Le z s)).
 { eapply ArithmeticTermNodesCodeBound.bound;[|pick O];pick O. }
 assert (Bound:derives G (Le (co z j) (co s j))) by (apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticProductComparison.monotone;[exact Z|apply reflexive]).
 assert (Path:derives G (bounded_prefix V1 S n t v (co z j))) by (pick O).
 unfold bounded_prefix in Path;eapply ex_elim;[exact Path|];unfold shift_formula;rewrite result_rename.
 match goal with |-derives (?A::?C) _=>assert (m:mv G (A::C) Datatypes.S) by (intros X X0;apply under,renaming;exact X0) end.
 pose proof (m _ M) as mm;rewrite ArithmeticStandardChainSyntax.chain_rename in mm;pose proof (m _ Sc) as sc;rewrite fact_rename in sc.
 eapply (recover _ (ren Datatypes.S p) _ _ _ _ (Var 0));[exact (moved _ _ _ _ _ _ m F)|exact mm|exact sc|eapply and_right;apply here|eapply transitive;[eapply and_left;apply here|exact (m _ Bound)]|exact (m _ K)].
Defined.
Theorem advance G p n t s v j Q (F:frame G p n t) (K:derives G (Le (co s j) (p 5))) (M:derives G (ArithmeticOriginalStepProgram.model (p 0) (p 1) (Succ(p 0)) Q))
 (Src:derives G (fact (p 1) (Succ(p 0)) Scope [n;s])) (Step:derives G (ArithmeticOriginalStepProgram.fact (p 0) Q n s v)) (Prefix:derives G (sf (p 0) (p 4) n t j s)):derives G (result p n t v (co s j)).
Proof.
 assert (I:derives G (ArithmeticConstructedStepInput.inputs (p 0) (p 1) (p 2) (p 3) (p 4) Q n t j s v)).
 {pose proof (models F) as O;unfold ArithmeticConstructedStepInput.inputs;apply and_intro;[eapply ArithmeticStandardChainSyntax.original;exact O|apply and_intro;[eapply ArithmeticStandardChainSyntax.normal;exact O|apply and_intro;[eapply ArithmeticStandardChainSyntax.head;exact O|apply and_intro;[eapply ArithmeticStandardChainSyntax.standard;exact O|apply and_intro;[exact M|apply and_intro;[exact Src|apply and_intro;[exact Step|exact Prefix]]]]]]]. }
 pose proof (ArithmeticConstructedStep.transport _ _ _ _ _ _ _ _ _ _ _ _ I) as P;unfold ArithmeticConstructedContractSyntax.package in P.
 eapply (eliminate 6 _);[|exact P];unfold raise;rewrite result_rename.
 match goal with |-derives (?A::?J) _=>pose proof (ArithmeticFusedZeroFrameWitnesses.raised 6 (ArithmeticConstructedContractSyntax.storage (p 0)) G A) as m end.
 eapply (compact _ (ren (fun i=>6+i) p) _ _ _ _ (up 6 j) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[exact (moved _ _ _ _ _ _ m F)|exact (m _ K)|apply here].
Qed.
End ArithmeticGreedyStandardAdvance.
Print Assumptions ArithmeticGreedyStandardAdvance.advance.
