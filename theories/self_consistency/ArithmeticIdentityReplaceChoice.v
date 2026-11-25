(** Choose the five identity-replacement tables from one original-data bound.
    The syntax and worker reserves are fixed before any offset horizon. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticVariableEnvironmentProgram ArithmeticVariableEnvironmentBounds ArithmeticVariableListBounds ArithmeticIdentityReplaceSetup
 ArithmeticPositiveModelTelescope ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroSelection.
Module ArithmeticIdentityReplaceChoice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation rn:=rename_term.
Definition syntax V:=Add V (ArithmeticVariableListBounds.limit V).
Definition worker V:=Add (syntax V) (ArithmeticVariableListBounds.limit (syntax V)).
Definition entries V:=ArithmeticVariableEnvironmentProgram.query (Succ (Succ (syntax V))) (worker V).
Definition price V:=Add (syntax V) (worker V).
Definition instance V R N T U A:=ArithmeticIdentityReplaceSetup.IdentityReplaceParameters
 (syntax V) V (worker V) (entries V) R N T U A.
Lemma syntax_ren V f:rn f (syntax V)=syntax (rn f V).
Proof. unfold syntax;cbn [rename_term];rewrite ArithmeticVariableListBounds.limit_rename;reflexivity. Qed.
Lemma worker_ren V f:rn f (worker V)=worker (rn f V).
Proof. unfold worker;cbn [rename_term];rewrite syntax_ren,ArithmeticVariableListBounds.limit_rename,syntax_ren;reflexivity. Qed.
Lemma entries_ren V f:rn f (entries V)=entries (rn f V).
Proof. unfold entries;rewrite ArithmeticVariableEnvironmentProgram.query_rename;cbn [rename_term];rewrite syntax_ren,worker_ren;reflexivity. Qed.
Lemma price_ren V f:rn f (price V)=price (rn f V).
Proof. unfold price;cbn [rename_term];rewrite syntax_ren,worker_ren;reflexivity. Qed.
Lemma instance_ren V R N T U A f:ArithmeticIdentityReplaceSetup.rename_parameters f (instance V R N T U A)=
 instance (rn f V) (rn f R) (rn f N) (rn f T) (rn f U) (rn f A).
Proof. unfold instance,ArithmeticIdentityReplaceSetup.rename_parameters,ArithmeticIdentityReplaceSetup.map_parameters;
 cbn [ArithmeticIdentityReplaceSetup.syntax_bound ArithmeticIdentityReplaceSetup.normal_bound ArithmeticIdentityReplaceSetup.worker_bound
 ArithmeticIdentityReplaceSetup.entry_bound ArithmeticIdentityReplaceSetup.syntax_table ArithmeticIdentityReplaceSetup.normal_table
 ArithmeticIdentityReplaceSetup.source_table ArithmeticIdentityReplaceSetup.worker_table ArithmeticIdentityReplaceSetup.entry_table];
 rewrite syntax_ren,worker_ren,entries_ren;reflexivity. Qed.
Definition requests V:=let open:=ArithmeticPositiveModelTelescope.original in
 let relative:=ArithmeticPositiveModelTelescope.relative in
 [open (syntax V);
 relative ArithmeticNormalizedProgram.program (up 1 V) (Var 0) (Succ (up 1 (syntax V)));
 relative ArithmeticHereditaryProgram.program (up 2 (syntax V)) (Var 1) (Succ (up 2 (syntax V)));
 relative ArithmeticHereditaryProgram.program (up 3 (worker V)) (Var 2) (Succ (up 3 (syntax V)));
 relative ArithmeticVariableEnvironmentProgram.program (up 4 (entries V)) (Var 3) (Succ (up 4 (syntax V)))].
Local Ltac table H:=
 pose proof H as M;unfold requests in M;apply and_left in M;
 unfold raise in M;cbn [rename_formula] in M;apply and_right in M;
 first [rewrite ArithmeticPositiveModelTelescope.original_certificate,ArithmeticCheckerFacts.model_rename in M|
 rewrite ArithmeticPositiveModelTelescope.relative_certificate,ArithmeticPositiveModelTelescope.relative_model_rename in M];
 cbn [List.length] in M;unfold shift_term,up in M;
 repeat first [rewrite ArithmeticEquality.rename_term_comp in M|rewrite syntax_ren in M|
 rewrite worker_ren in M|rewrite entries_ren in M|progress cbn [rename_term] in M];exact M.
Definition from_tables G V (H:derives G (ArithmeticPositiveModelTelescope.certificates (requests V))):
 derives G (ArithmeticIdentityReplaceSetup.conditions (instance (up 5 V) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))).
Proof.
 unfold ArithmeticIdentityReplaceSetup.conditions,instance;
 cbn [ArithmeticIdentityReplaceSetup.syntax_bound ArithmeticIdentityReplaceSetup.normal_bound ArithmeticIdentityReplaceSetup.worker_bound
 ArithmeticIdentityReplaceSetup.entry_bound ArithmeticIdentityReplaceSetup.syntax_table ArithmeticIdentityReplaceSetup.normal_table
 ArithmeticIdentityReplaceSetup.source_table ArithmeticIdentityReplaceSetup.worker_table ArithmeticIdentityReplaceSetup.entry_table].
 apply and_intro;[table H|].
 apply and_right in H;apply and_intro;[table H|].
 apply and_right in H;apply and_intro;[table H|].
 apply and_right in H;apply and_intro;[table H|].
 apply and_right in H;apply and_intro;[table H|].
 apply and_intro;[unfold syntax;apply ArithmeticDigitBounds.extend_left|
 apply and_intro;[unfold worker;apply ArithmeticDigitBounds.extend_left|apply reflexive]].
Defined.
Definition construct G V X
 (next:forall K f,mv G K f->forall R N T U A,
 derives K (ArithmeticIdentityReplaceSetup.conditions (instance (rn f V) R N T U A))->derives K (rename_formula f X)):
 derives G X.
Proof.
 apply (ArithmeticPositiveModelTelescope.use_certificates G (requests V) X).
 match goal with |-derives ?K _=>assert (m:mv G K (fun i=>5+i)) by
 (intros Y HY;apply under;exact (ArithmeticPositiveModelTelescope.push (requests V) G Y HY)) end.
 eapply (next _ (fun i=>5+i) m (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));apply from_tables,here.
Defined.
Definition syntax_price G V:derives G (Le (syntax V) (price V)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition worker_price G V:derives G (Le (worker V) (price V)).
Proof. apply ArithmeticDigitBounds.extend_left. Defined.
End ArithmeticIdentityReplaceChoice.
Print Assumptions ArithmeticIdentityReplaceChoice.construct.
