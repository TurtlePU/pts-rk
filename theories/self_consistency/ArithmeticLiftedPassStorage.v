(** A single copy table and a single lifted-pass table serve every
    positive cap and every subterm of the history. Their numerical bounds
    are functions only of the original fixed observers. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticStructuralCallBounds ArithmeticCallSyntax ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticPositiveMonotonicity ArithmeticRelativeModelCarrier ArithmeticModelCarrier ArithmeticStampCopyProgram ArithmeticStampCopySupply ArithmeticStampCopyStorage ArithmeticRankedSubstitutionBudget ArithmeticContractumStampStore ArithmeticRankedCompactRows ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticLiftedPassStorage.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation price:=ArithmeticContractumStampStore.price.
Local Abbreviation cq:=ArithmeticStampCopyProgram.query.
Local Abbreviation sq:=ArithmeticLiftedPassProgram.query.
Local Abbreviation cm:=ArithmeticStampCopyProgram.model.
Local Abbreviation cp:=ArithmeticStampCopyProgram.copied.
Definition cost B W d l U:=let w:=Add B (Add (price B W d l) (Add l U)) in cq w w w w w.
Definition bound (p:fs) U:=cost (rank p) (p 1) (p 2) (rank p) U.
Definition size (p:fs) U:=let B:=rank p in Add (sq B B B B B) (bound p U).
Definition fields (p:fs) (i:nat):=match i with 0=>size p (p 11)|1=>p 14|2=>p 12|3=>p 11|4=>p 13|_=>bound p (p 11) end.
Definition ready (p q:fs):=And (Eq (q 2) (p 11)) (And (Eq (q 1) (p 12)) (And (cm (bound p (p 11)) (p 12) (Succ(p 11)) (p 13)) (ArithmeticLiftedPassConstructors.tables (fields p)))).
Lemma cost_ren B W d l U f:rn f (cost B W d l U)=cost (rn f B) (rn f W) (rn f d) (rn f l) (rn f U).
Proof. unfold cost,cq;rewrite ArithmeticCallSyntax.invoke_rename;cbn [map rename_term];rewrite ArithmeticContractumStampStore.price_ren;reflexivity. Qed.
Lemma bound_ren p U f:rn f (bound p U)=bound (ren f p) (rn f U).
Proof. unfold bound;rewrite cost_ren,ArithmeticUniformStampObservers.rank_ren;reflexivity. Qed.
Lemma size_ren p U f:rn f (size p U)=size (ren f p) (rn f U).
Proof. unfold size,sq;cbn [rename_term];rewrite ArithmeticCallSyntax.invoke_rename,bound_ren;cbn [map];rewrite ArithmeticUniformStampObservers.rank_ren;reflexivity. Qed.
Lemma ready_ren p q f:rename_formula f (ready p q)=ready (ren f p) (ren f q).
Proof. unfold ready,ArithmeticLiftedPassConstructors.tables,fields;cbn [rename_formula];rewrite ArithmeticStampCopyProgram.model_rename,ArithmeticLiftedPassProgram.model_ren;cbn [rename_term];rewrite bound_ren,size_ren;reflexivity. Qed.
Definition coordinates (B W d l U:term) (i:nat):=match i with 0=>B|1=>W|2=>d|3=>l|_=>U end.
Definition monotone G B W d D l L U (H:derives G (Le d D)) (F:derives G (Le l L)):derives G (Le (cost B W d l U) (cost B W D L U)).
Proof.
 assert (P:derives G (Le (price B W d l) (price B W D L))).
 { apply (ArithmeticContractumStampStore.monotone G (price (Var 0) (Var 1) (Var 2) (Var 3)) (ArithmeticContractumStampStore.coordinates B W d l) (ArithmeticContractumStampStore.coordinates B W D L));intros [|[|[|i]]];first [exact H|exact F|apply reflexive]. }
 assert (Q:derives G (Le (Add B (Add (price B W d l) (Add l U))) (Add B (Add (price B W D L) (Add L U))))) by (repeat first [exact P|exact F|apply reflexive|apply ArithmeticAdditionOrder.monotone]).
 unfold cost,cq,invoke;cbn [tuple_term];repeat first [exact Q|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. Qed.
Definition edge_bound G p d n t l g h c u a j W (L:derives G (row p d n t l g h)) (R:derives G (row p c n u a g j)):derives G (Le (sq n t l u a) (size p W)).
Proof. pose (q:=ArithmeticUniformRankedNodes.pars p);pose proof (and_left _ _ _ L) as lc;pose proof (and_left _ _ _ R) as rc.
 eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];unfold sq,invoke;cbn [tuple_term];repeat apply ArithmeticStructuralCallBounds.pair_monotone;first [apply reflexive|exact (ArithmeticRankedCompactRows.field G q d n t l g h 1 lc)|exact (ArithmeticRankedCompactRows.field G q d n t l g h 2 lc)|exact (ArithmeticRankedCompactRows.field G q d n t l g h 3 lc)|exact (ArithmeticRankedCompactRows.field G q c n u a g j 2 rc)|exact (ArithmeticRankedCompactRows.field G q c n u a g j 3 rc)].
Defined.
Definition copy_to G V W R U C H a k t l result (B:derives G (Le V W)) (M:derives G (cm V R (Succ U) C)) (N:derives G (cm W R (Succ U) H)) (O:derives G (cp C V a k t l result)):derives G (cp H W a k t l result).
Proof. apply and_intro;[eapply transitive;[eapply and_left;exact O|apply ArithmeticSuccessorDeductions.successor_monotone;exact B]|].
 eapply ArithmeticPositiveMonotonicity.use_included;[eapply (ArithmeticRelativeModelCarrier.included_models G ArithmeticStampCopyProgram.program V W R (Succ U) R (Succ U) C H);[exact B|apply reflexive| |exact M|exact N]|eapply and_left;exact O|eapply and_right;exact O].
 apply all_intro,imp_intro,imp_intro,imp_intro,here.
Qed.
End ArithmeticLiftedPassStorage.
Print Assumptions ArithmeticLiftedPassStorage.copy_to.
