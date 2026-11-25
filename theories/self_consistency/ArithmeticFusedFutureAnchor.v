(** An actual typed prefix admits composition at its current context.
    Only its literal context head enters the small lookup recovery budget.
    The bounded original checker is constructed internally. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticCallSyntax ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticOriginalModelExistence ArithmeticIndexOffset
 ArithmeticOffsetLookupSyntax ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetInsertion ArithmeticTypedOffsetPrefix ArithmeticFusedContextRecovery ArithmeticFusedLookupIndex ArithmeticContextLookupModelSyntax
 ArithmeticContextLookupRecovery ArithmeticFusedFuturePrefixComposition ArithmeticFusedFutureRebase.
Module ArithmeticFusedFutureAnchor.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module K:=ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels.
Module A:=ArithmeticFusedFutureRebase.ArithmeticFusedFutureRebase.
Local Abbreviation mb:=ArithmeticFusedContextRecovery.capacity.
Local Abbreviation cb:=ArithmeticContextLookupModelSyntax.completion_limit.
Local Abbreviation ctx B R n X:=(fact R (Succ B) Context [n;X]).
Local Abbreviation get B R X i a:=(fact R (Succ B) Lookup [X;i;a]).
Local Abbreviation b:=scope_bound.
Local Abbreviation r:=scope_table.
Local Abbreviation out:=out_bound.
Local Abbreviation t:=out_original.
Local Abbreviation sub:=substitutions.
Local Abbreviation rn:=rename_term.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition floor data:=Add (mb data) (cb (mb data)).
Lemma floor_ren data f:rn f (floor data)=floor (rn f data).
Proof. unfold floor;cbn [rename_term];rewrite ArithmeticContextLookupModelSyntax.completion_limit_rename,!ArithmeticFusedContextRecovery.capacity_rename;reflexivity. Qed.
Definition start P n D d X h data:=And (ArithmeticTypingOffsetSetup.conditions P) (And (ArithmeticTypedOffsetPrefix.state P n D d X)
 (And (ctx (b P) (r P) n D) (And (Le (Add d h) (amount P)) (And (Le (invoke Context [Add n d;X]) data) (Le (floor data) (b P)))))).
Definition ready P n D d X h data R:=And (start P n D d X h data) (And (model (mb data) R (Succ (mb data))) (ctx (mb data) R (Add n d) X)).
Lemma start_ren P n D d X h data f:rename_formula f (start P n D d X h data)=start (rename_parameters f P) (rn f n) (rn f D) (rn f d) (rn f X) (rn f h) (rn f data).
Proof. unfold start;cbn [rename_formula];rewrite ArithmeticTypingOffsetSetup.conditions_rename,ArithmeticTypedOffsetPrefix.state_rename,fact_rename;cbn [rename_term];rewrite ArithmeticCallSyntax.invoke_rename,floor_ren;reflexivity. Qed.
Lemma ready_ren P n D d X h data R f:rename_formula f (ready P n D d X h data R)=ready (rename_parameters f P) (rn f n) (rn f D) (rn f d) (rn f X) (rn f h) (rn f data) (rn f R).
Proof. unfold ready;cbn [rename_formula];rewrite start_ren,model_rename,fact_rename;cbn [rename_term];rewrite ArithmeticFusedContextRecovery.capacity_rename;reflexivity. Qed.
Definition compact G P n D d X h data R (H:derives G (start P n D d X h data)) (M:derives G (model (mb data) R (Succ (mb data)))):derives G (ready P n D d X h data R).
Proof. apply and_intro;[exact H|apply and_intro;[exact M|]].
 eapply (ArithmeticFusedContextRecovery.recover _ (out P) (t P) _ R data);[apply K.target_original;field H|exact M|apply reflexive|field (and_left _ _ _ (and_right _ _ _ H))|field H].
Defined.
Definition point G P n D d X h data R i a j v (H:derives G (ready P n D d X h data R)) (L:derives G (get (b P) (r P) D i a))
 (I:derives G (ArithmeticIndexOffset.offset Zero d i j)) (F:derives G (ArithmeticOffsetSubstitutionSyntax.offset (sub P) Zero d a v)):derives G (get (b P) (r P) X j v).
Proof.
 pose proof (and_left _ _ _ H) as S;pose proof (and_left _ _ _ S) as M;pose proof (and_left _ _ _ (and_right _ _ _ S)) as PS.
 pose proof (K.target_original _ _ M) as T.
 assert (T':derives G (ctx (out P) (t P) (Add n d) X)) by (field PS).
 assert (O:derives G (get (out P) (t P) X j v)).
 { eapply ArithmeticOffsetLookupSyntax.use_map;[field PS| |exact L|exact I|exact F].
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[field S|exact (K.amount_input_bound _ _ M)]]. }
 eapply (ArithmeticContextLookupRecovery.recover _ (mb data) R (b P) (r P) (out P) (t P) (Add n d));[field H|exact (K.scope_original _ _ M)|exact T| |exact (ArithmeticTypingOffsetInsertion.scope_target _ _ M)|field H| |exact O].
 - eapply transitive;[apply ArithmeticDigitBounds.extend_left|field S].
 - exact (ArithmeticFusedLookupIndex.bound _ _ _ _ _ _ _ T T' O).
Defined.
Definition middle G P n D d X h data R (H:derives G (ready P n D d X h data R)):derives G (ArithmeticFusedFuturePrefixComposition.middle P D X d).
Proof. pose (B:=ArithmeticOffsetLookupSyntax.bound (sub P) (b P));pose proof (push 4 B G _ H) as HH;unfold raise in HH;rewrite ready_ren in HH.
 apply introduce,imp_intro,imp_intro,imp_intro;eapply (point _ (up_parameters 4 P) (up 4 n) (up 4 D) (up 4 d) (up 4 X) (up 4 h) (up 4 data) (up 4 R));
 [apply under,under,under;exact HH|apply under,under,here|apply under,here|apply here]. Defined.
Definition finish G P n D d X h data R (H:derives G (ready P n D d X h data R)):derives G (A.anchor P n D d X h).
Proof. pose proof (and_left _ _ _ H) as S;pose proof (and_left _ _ _ S) as M.
 apply and_intro;[exact M|apply and_intro;[field S|apply and_intro;[|apply and_intro;[exact (middle _ _ _ _ _ _ _ _ _ H)|field S]]]].
 eapply (ArithmeticModelCarrier.original_fact _ (mb data) (b P) R (r P));[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|field S]|field H|exact (K.scope_original _ _ M)|field H].
Defined.
Definition construct G P n D d X h data (H:derives G (start P n D d X h data)):derives G (A.anchor P n D d X h).
Proof. pose proof (renaming _ _ Datatypes.S H) as HH;rewrite start_ren in HH.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (mb data) (Succ (mb data)))|].
 unfold shift_formula;rewrite A.anchor_ren;eapply finish,compact;[apply under;exact HH|].
 match goal with |-derives (?w::?J) _=>pose proof (and_right _ _ _ (here J w)) as M;unfold shift_term in M;cbn [rename_term] in M;rewrite ArithmeticFusedContextRecovery.capacity_rename in M;exact M end.
Defined.
End ArithmeticFusedFutureAnchor.
Print Assumptions ArithmeticFusedFutureAnchor.construct.
