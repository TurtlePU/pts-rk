(** Read a physical source prefix in an independently preselected classifier
    checker. The two offset graphs need no ordering. The current original
    source judgment pays for recovery of its lookup and well-formedness. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFactTransport ArithmeticNormalizedProgram ArithmeticIndexOffset ArithmeticOffsetSubstitutionSetup
 ArithmeticOffsetLookupSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypedOffsetPrefix ArithmeticContextLookupModelSyntax ArithmeticContextLookupRecovery
 ArithmeticFusedFuturePrefixComposition ArithmeticFusedLookupIndex ArithmeticFusedFutureCrossOffset.
Module ArithmeticFusedFutureSourcePrefix.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module K:=ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels.
Local Abbreviation off P d t u:=(ArithmeticTypingOffsetOrigin.offset P Zero d t u).
Local Abbreviation ctx W T n X:=(fact T (Succ W) Context [n;X]).
Local Abbreviation get W T D i A:=(fact T (Succ W) Lookup [D;i;A]).
Local Abbreviation scw:=Q.scope_bound.
Local Abbreviation sct:=Q.scope_table.
Local Abbreviation out:=Q.out_bound.
Local Abbreviation ot:=Q.out_original.
Local Abbreviation sub:=Q.substitutions.
Local Abbreviation ob P:=(ArithmeticOffsetSubstitutionSetup.source_bound (sub P)).
Local Abbreviation wf:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation rn:=rename_term.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition start P V n D d X B R:=And (wf P) (And (wf V) (And (Le (scw V) (scw P))
 (And (Le d (ob P)) (And (Le d (ob V)) (And (ctx (scw V) (sct V) n D) (And (ArithmeticTypedOffsetPrefix.state P n D d X)
 (And (model B R (Succ B)) (And (ctx B R (Add n d) X) (Le (ArithmeticContextLookupModelSyntax.completion_limit B) (out V)))))))))).
Lemma start_ren P V n D d X B R f:rename_formula f (start P V n D d X B R)=start (Q.rename_parameters f P) (Q.rename_parameters f V)
 (rn f n) (rn f D) (rn f d) (rn f X) (rn f B) (rn f R).
Proof. unfold start;cbn [rename_formula];rewrite !ArithmeticTypingOffsetSetup.conditions_rename,!fact_rename,ArithmeticTypedOffsetPrefix.state_rename,model_rename,ArithmeticContextLookupModelSyntax.completion_limit_rename;reflexivity. Qed.
Definition lookup G P V n D d X B R i a j v (H:derives G (start P V n D d X B R)) (L:derives G (get (scw V) (sct V) D i a))
 (I:derives G (ArithmeticIndexOffset.offset Zero d i j)) (T:derives G (off V d a v)):derives G (get (out V) (ot V) X j v).
Proof.
 assert (p:derives G (wf P)) by (field H). assert (q:derives G (wf V)) by (field H).
 assert (root:derives G (ctx (scw V) (sct V) n D)) by (field H).
 assert (grow:forall op xs,derives G (fact (sct V) (Succ (scw V)) op xs)->derives G (fact (sct P) (Succ (scw P)) op xs)).
 { intros op xs h;eapply ArithmeticModelCarrier.original_fact;[field H|exact (K.scope_original _ _ q)|exact (K.scope_original _ _ p)|exact h]. }
 pose proof (grow _ _ L) as low;pose proof (grow _ _ root) as oldctx.
 assert (cross:derives G (ArithmeticFusedFutureCrossOffset.start V P n d a)) by (unfold ArithmeticFusedFutureCrossOffset.start;
 repeat first [exact p|exact q|exact (ArithmeticFusedFuturePrefixComposition.scoped _ V n D i a q root L)|exact (ArithmeticFusedFuturePrefixComposition.scoped _ P n D i a p oldctx low)|field H|apply and_intro]).
 assert (st:derives G (ArithmeticTypedOffsetPrefix.state P n D d X)) by (field H).
 pose proof (ArithmeticOffsetLookupSyntax.use_map G (sub P) (scw P) (sct P) (out P) (ot P) D X Zero d i a j v ltac:(field st) ltac:(field H) low I
 (ArithmeticFusedFutureCrossOffset.transfer _ V P n d a v cross T)) as hi.
 eapply or_elim;[exact (ArithmeticDiscreteOrder.compare G (out P) (out V))| |].
 - eapply (ArithmeticModelCarrier.original_fact _ (out P) (out V) (ot P) (ot V));[apply here|apply under;exact (K.target_original _ _ p)|apply under;exact (K.target_original _ _ q)|apply under;exact hi].
 - eapply (ArithmeticContextLookupRecovery.recover _ B R (out V) (ot V) (out P) (ot P) (Add n d));[apply under;field H|apply under;exact (K.target_original _ _ q)|apply under;exact (K.target_original _ _ p)|
   apply under;field H|apply ArithmeticCallBounds.forget_successor,here|apply under;field H|apply under;exact (ArithmeticFusedLookupIndex.bound _ _ _ (Add n d) X j v (K.target_original _ _ p) (and_left _ _ _ st) hi)|apply under;exact hi].
Defined.
Definition mapped G P V n D d X B R (H:derives G (start P V n D d X B R)):derives G (ArithmeticTypedOffsetPrefix.mapped V D X d).
Proof. pose (b:=ArithmeticOffsetLookupSyntax.bound (sub V) (scw V));pose proof (push 4 b G _ H) as HH;unfold raise in HH;rewrite start_ren in HH.
 apply introduce,imp_intro,imp_intro,imp_intro;eapply (lookup _ (Q.up_parameters 4 P) (Q.up_parameters 4 V) (up 4 n) (up 4 D) (up 4 d) (up 4 X)
 (up 4 B) (up 4 R));[apply under,under,under;exact HH|apply under,under,here|apply under,here|apply here]. Defined.
Definition transfer G P V n D d X B R (H:derives G (start P V n D d X B R))
 (W:derives G (fact (Q.src_aux V) (Succ (Q.src_bound V)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [Add n d;X])):derives G (ArithmeticTypedOffsetPrefix.state V n D d X).
Proof. pose proof (ArithmeticTypedOffsetPrefix.initial G V (Add n d) X ltac:(field H) W) as Z. pose proof (arithmetic G _ (addition_zero (Add n d))) as eq.
 apply and_intro;[|apply and_intro;[field Z|apply and_intro;[|exact (mapped _ _ _ _ _ _ _ _ _ H)]]];
 eapply ArithmeticFactTransport.transport;[|field Z| |field Z];split;[exact eq|split;[apply eq_reflexivity|exact tt]|exact eq|split;[apply eq_reflexivity|exact tt]].
Defined.
End ArithmeticFusedFutureSourcePrefix.
Print Assumptions ArithmeticFusedFutureSourcePrefix.transfer.
