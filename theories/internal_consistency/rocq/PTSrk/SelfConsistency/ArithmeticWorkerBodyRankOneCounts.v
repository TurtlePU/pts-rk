(** Changing only the node-count budget preserves the auxiliary least models.
    At the rank-one beta branch the lambda's body and the image are recovered
    from the actual generated siblings and their independently obtained counts. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticAdditionCancellation
 ArithmeticMultiplicationLaws ArithmeticProductComparison ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions
 ArithmeticQuantifierBlocks ArithmeticPrefixRules ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticScopeConstructors ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticTermNodesProgram ArithmeticTermNodesViews ArithmeticShiftNodesSyntax ArithmeticCallBounds ArithmeticBoundedTermNodes
 ArithmeticEnvironmentNodesProgram ArithmeticEnvironmentNodesSetup ArithmeticEnvironmentNodesPreservation ArithmeticAfterStepBeta
 ArithmeticReplacementNodeAssembly ArithmeticReplacementNodesSyntax ArithmeticWorkerBodyIdentityCounts ArithmeticWorkerBodyRankOneWeight.
Module ArithmeticWorkerBodyRankOneCounts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentNodesSetup.ArithmeticEnvironmentNodesSetup.
Definition at_budget P b:=EnvironmentNodeParameters (syntax_bound P) (syntax_table P) (raw_bound P) (raw_table P)
 (node_bound P) (node_table P) (list_bound P) (list_table P) b.
Definition narrow G P b (M:derives G (conditions P)) (pos:derives G (Le (Succ Zero) b))
 (fits:derives G (Le b (entry_bound P))) : derives G (conditions (at_budget P b)).
Proof.
 apply and_intro;[exact (syntax_model _ _ M)|apply and_intro;[exact (raw_model _ _ M)|]].
 apply and_intro;[exact (node_model _ _ M)|apply and_intro;[exact (list_model _ _ M)|]].
 apply and_intro;[eapply transitive;[apply ArithmeticShiftNodesSyntax.query_monotone;[exact fits|apply reflexive]|exact (list_capacity _ _ M)]|].
 apply and_intro;[eapply transitive;[apply ArithmeticShiftNodesSyntax.query_monotone;[apply reflexive|exact fits]|exact (node_capacity _ _ M)]|exact pos].
Defined.
Definition count P b t:=ArithmeticBoundedTermNodes.entry (node_bound P) (node_table P) b t.
Lemma count_rename P b t f : rename_formula f (count P b t)=count (rename_parameters f P) (rename_term f b) (rename_term f t).
Proof. unfold count;rewrite ArithmeticBoundedTermNodes.entry_rename;reflexivity. Qed.
Lemma count_subst P b t f : subst_formula f (count P b t)=count (subst_parameters f P) (subst_term f b) (subst_term f t).
Proof. unfold count;rewrite ArithmeticBoundedTermNodes.entry_subst;reflexivity. Qed.
Definition head G P t k (M:derives G (conditions P)) (tW:derives G (Le t (raw_bound P)))
 (kB:derives G (Le k (entry_bound P))) : derives G (Le (ArithmeticTermNodesProgram.query t k) (node_bound P)).
Proof. eapply transitive;[apply ArithmeticShiftNodesSyntax.query_monotone;[eapply transitive;[exact tW|apply ArithmeticDigitBounds.extend_left]|exact kB]|exact (node_capacity _ _ M)]. Defined.
Definition node G P q a b i j k (M:derives G (conditions P))
 (cap:derives G (Le (binary (ArithmeticBinaryConstructors.tag q) a b) (raw_bound P))) (fits:derives G (Le k (entry_bound P)))
 (join:derives G (Le (Succ (Add i j)) k)) (left:derives G (count P i a)) (right:derives G (count P j b)) :
 derives G (count P k (binary (ArithmeticBinaryConstructors.tag q) a b)).
Proof.
 eapply ArithmeticBoundedTermNodes.enlarge;[eapply left_equality;[apply symmetry,ArithmeticMultiplicationLaws.one_right|exact join]|].
 eapply (ArithmeticReplacementNodeAssembly.node _ _ _ q a b i j (Succ Zero));[exact (node_model _ _ M)|apply reflexive| | |].
 - eapply (head _ P);[exact M|exact cap|].
   eapply left_equality;[apply symmetry,ArithmeticMultiplicationLaws.one_right|eapply transitive;[exact join|exact fits]].
 - eapply ArithmeticBoundedTermNodes.enlarge;[eapply right_equality;[apply symmetry,ArithmeticMultiplicationLaws.one_right|apply reflexive]|exact left].
 - eapply ArithmeticBoundedTermNodes.enlarge;[eapply right_equality;[apply symmetry,ArithmeticMultiplicationLaws.one_right|apply reflexive]|exact right].
Defined.
Definition second G V T x a b s (MN:derives G (ArithmeticTermNodesProgram.model V T))
 (F:derives G (ArithmeticTermNodesProgram.fact V T (binary TLam a b) s)) (B:derives G (Le s x)) :
 derives G (ArithmeticBoundedTermNodes.entry V T x b).
Proof.
 pose proof (ArithmeticTermNodesViews.node_view G ArithmeticBinaryConstructors.LamNode V T a b s MN F) as view.
 pose proof (push 2 V G _ B) as PB;unfold raise in PB;cbn [rename_formula] in PB.
 unfold ArithmeticTermNodesViews.view in view;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact view].
 unfold raise;rewrite ArithmeticBoundedTermNodes.entry_rename.
 match goal with |-derives (?F::?C) _=>pose proof (here C F) as pt end.
 eapply ArithmeticBoundedTermNodes.introduce;[eapply transitive;[eapply ArithmeticAfterStepBeta.second;exact pt|apply under;exact PB]|eapply and_right;eapply and_right;exact pt].
Defined.
Definition body_count G V T x a b (MN:derives G (ArithmeticTermNodesProgram.model V T))
 (F:derives G (ArithmeticBoundedTermNodes.entry V T x (binary TLam a b))) :
 derives G (ArithmeticBoundedTermNodes.entry V T x b).
Proof.
 pose proof (renaming _ _ Datatypes.S MN) as PM;rewrite ArithmeticTermNodesProgram.model_rename in PM.
 eapply ex_elim;[exact F|];unfold shift_formula;rewrite ArithmeticBoundedTermNodes.entry_rename.
 match goal with |-derives (?Q::?C) _=>pose proof (and_right _ _ _ (here C Q)) as f end.
 unfold shift_term in f;rewrite ArithmeticBinaryConstructors.binary_rename in f.
 eapply second;[relax PM|exact f|eapply and_left;apply here].
Defined.
Definition beta G P H n t u v x y (M:derives G (conditions P)) (MW:derives G (ArithmeticWorkerBodyIdentityCounts.worker P H))
 (xy:derives G (Le (Mul x y) (entry_bound P))) (pos:derives G (Le (Succ Zero) y)) (yB:derives G (Le y (entry_bound P)))
 (body:derives G (count P x t)) (image:derives G (count P y u))
 (call:derives G (ArithmeticHereditaryFacts.fact H (Succ (raw_bound P)) SubstituteForm [Zero;Zero;n;t;u;v])) : derives G (count P (Mul x y) v).
Proof.
 pose proof (narrow _ _ _ M pos yB) as narrowed.
 pose proof (renaming _ _ Datatypes.S narrowed) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S MW) as PW;rewrite ArithmeticWorkerBodyIdentityCounts.worker_rename in PW.
 pose proof (renaming _ _ Datatypes.S image) as PU;rewrite count_rename in PU.
 pose proof (renaming _ _ Datatypes.S call) as PC;rewrite ArithmeticHereditaryFacts.fact_rename in PC;cbn [map rename_term] in PC.
 pose proof (renaming _ _ Datatypes.S xy) as PX;cbn [rename_formula rename_term] in PX.
 pose proof (renaming _ _ Datatypes.S M) as PM0;rewrite conditions_rename in PM0.
 eapply ex_elim;[exact body|];unfold shift_formula;rewrite count_rename;cbn [rename_term].
 match goal with |-derives (?Q::?C) _=>pose proof (and_left _ _ _ (here C Q)) as dX;pose proof (and_right _ _ _ (here C Q)) as fd end.
 pose proof (ArithmeticProductComparison.left_monotone _ _ _ (shift_term y) dX) as dY.
 eapply ArithmeticBoundedTermNodes.enlarge;[exact dY|].
 eapply (ArithmeticWorkerBodyIdentityCounts.single_count _ (rename_parameters Datatypes.S (at_budget P y)) (shift_term H)
   (shift_term n) (shift_term t) (shift_term u) (shift_term v) (Var 0));[relax PM|relax PW| |exact fd|relax PU|relax PC].
 eapply (head _ (rename_parameters Datatypes.S P));[relax PM0|apply reflexive|eapply transitive;[exact dY|relax PX]].
Defined.
End ArithmeticWorkerBodyRankOneCounts.
