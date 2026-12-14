(** An observed rank-one application can contract a lambda produced by an
    arbitrarily nested sibling computation. Both the neutral and contracting
    rules use the same count budget from the two original source fields. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticDigitSubstitution ArithmeticFormulaActions
 ArithmeticPrefixRules ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticTermNodesBounds ArithmeticArgumentPruning ArithmeticHereditaryProgram
 ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticRelativeHornArguments ArithmeticRelativeHornCases ArithmeticRelativeHornSyntax
 ArithmeticFactTransport ArithmeticTermNodesProgram ArithmeticBoundedTermNodes ArithmeticEnvironmentNodesSetup
 ArithmeticWorkerBodyZeroProjection ArithmeticWorkerBodyIdentityCounts ArithmeticWorkerBodyRankOneCounts ArithmeticWorkerBodyRankOneWeight.
Module ArithmeticWorkerBodyRankOneApply.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticEnvironmentNodesSetup.ArithmeticEnvironmentNodesSetup ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticWorkerBodyRankOneCounts.ArithmeticWorkerBodyRankOneCounts.
Definition parent b i j:=ArithmeticWorkerBodyRankOneWeight.weight b (binary TApp i j).
Lemma parent_rename b i j f : rename_term f (parent b i j)=parent (rename_term f b) (rename_term f i) (rename_term f j).
Proof. unfold parent,ArithmeticWorkerBodyRankOneWeight.weight;cbn [rename_term];rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition neutral G P b i j f u v (M:derives G (conditions P))
 (B:derives G (Le (parent b i j) (entry_bound P))) (V:derives G (Le v (raw_bound P))) (EV:derives G (Eq v (binary TApp f u)))
 (F:derives G (count P (ArithmeticWorkerBodyRankOneWeight.weight b i) f))
 (U:derives G (count P (ArithmeticWorkerBodyRankOneWeight.weight b j) u)) : derives G (count P (parent b i j) v).
Proof.
 eapply ArithmeticBoundedTermNodes.transport;[apply symmetry;exact EV|].
 eapply (node _ P ArithmeticBinaryConstructors.AppNode);[exact M|eapply left_equality;[exact EV|exact V]|exact B|
 apply ArithmeticWorkerBodyRankOneWeight.node|exact F|exact U].
Defined.
Definition contract G P H n b i j Ann t u v
 (M:derives G (conditions P)) (MW:derives G (ArithmeticWorkerBodyIdentityCounts.worker P H))
 (B:derives G (Le (parent b i j) (entry_bound P)))
 (F:derives G (count P (ArithmeticWorkerBodyRankOneWeight.weight b i) (binary TLam Ann t)))
 (U:derives G (count P (ArithmeticWorkerBodyRankOneWeight.weight b j) u))
 (S:derives G (ArithmeticHereditaryFacts.fact H (Succ (raw_bound P)) SubstituteForm [Zero;Zero;n;t;u;v])) :
 derives G (count P (parent b i j) v).
Proof.
 eapply ArithmeticBoundedTermNodes.enlarge;[apply ArithmeticWorkerBodyRankOneWeight.product|].
 eapply beta;[exact M|exact MW|eapply transitive;[apply ArithmeticWorkerBodyRankOneWeight.product|exact B]|
 apply ArithmeticWorkerBodyRankOneWeight.positive| |eapply body_count;[exact (node_model _ _ M)|exact F]|exact U|exact S].
 eapply transitive;[|exact B]. apply ArithmeticWorkerBodyRankOneWeight.monotone,ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound.
Defined.

Ltac under_rule h w ctx M MW B F U V :=
   pose proof (push h w ctx _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM;
   pose proof (push h w ctx _ MW) as PW;unfold raise in PW;rewrite ArithmeticWorkerBodyIdentityCounts.worker_rename in PW;
   pose proof (push h w ctx _ B) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite parent_rename in PB;
   pose proof (push h w ctx _ F) as PF;unfold raise in PF;rewrite count_rename in PF;
   pose proof (push h w ctx _ U) as PU;unfold raise in PU;rewrite count_rename in PU;
   pose proof (push h w ctx _ V) as PV;unfold raise in PV;cbn [rename_formula] in PV;
   unfold branch,raise;rewrite count_rename,parent_rename.

Definition apply_one G P H n b i j f u v
 (M:derives G (conditions P)) (MW:derives G (ArithmeticWorkerBodyIdentityCounts.worker P H))
 (B:derives G (Le (parent b i j) (entry_bound P)))
 (F:derives G (count P (ArithmeticWorkerBodyRankOneWeight.weight b i) f))
 (U:derives G (count P (ArithmeticWorkerBodyRankOneWeight.weight b j) u))
 (A:derives G (ArithmeticHereditaryFacts.fact H (Succ (raw_bound P)) Apply [Succ Zero;n;f;u;v])) : derives G (count P (parent b i j) v).
Proof.
 pose proof (ArithmeticHereditaryConstructors.recursive_field G _ H Apply [Succ Zero;n;f;u;v] 4 A) as V;cbn [nth] in V.
 eapply (ArithmeticHereditaryFacts.cases _ Apply (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) H (Succ (raw_bound P)) [Succ Zero;n;f;u;v]);[|exact MW|exact A].
 split;[|]. 
 { under_rule 4 (raw_bound P) G M MW B F U V.
   let args:=constr:([Var 0;Var 1;unary TSort (Var 2);Var 3;binary TApp (unary TSort (Var 2)) (Var 3)]) in
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_leaf TSort) Apply args [Succ Zero;n;f;u;v] 0 ER;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_leaf TSort) Apply args [Succ Zero;n;f;u;v] 1 EN;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_leaf TSort) Apply args [Succ Zero;n;f;u;v] 2 EF;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_leaf TSort) Apply args [Succ Zero;n;f;u;v] 3 EU;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_leaf TSort) Apply args [Succ Zero;n;f;u;v] 4 EV.
   eapply neutral;[relax PM|relax PB|relax PV| |relax PF|relax PU].
   eapply transitivity;[apply symmetry;exact EV|apply ArithmeticBinaryConstructors.binary_equal;assumption]. }
 split;[|]. 
 { under_rule 4 (raw_bound P) G M MW B F U V.
   let args:=constr:([Var 0;Var 1;unary TVar (Var 2);Var 3;binary TApp (unary TVar (Var 2)) (Var 3)]) in
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_leaf TVar) Apply args [Succ Zero;n;f;u;v] 0 ER;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_leaf TVar) Apply args [Succ Zero;n;f;u;v] 1 EN;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_leaf TVar) Apply args [Succ Zero;n;f;u;v] 2 EF;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_leaf TVar) Apply args [Succ Zero;n;f;u;v] 3 EU;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_leaf TVar) Apply args [Succ Zero;n;f;u;v] 4 EV.
   eapply neutral;[relax PM|relax PB|relax PV| |relax PF|relax PU].
   eapply transitivity;[apply symmetry;exact EV|apply ArithmeticBinaryConstructors.binary_equal;assumption]. }
 split;[|]. 
 { under_rule 5 (raw_bound P) G M MW B F U V.
   let args:=constr:([Var 0;Var 1;binary TPi (Var 2) (Var 3);Var 4;binary TApp (binary TPi (Var 2) (Var 3)) (Var 4)]) in
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_node TPi) Apply args [Succ Zero;n;f;u;v] 0 ER;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_node TPi) Apply args [Succ Zero;n;f;u;v] 1 EN;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_node TPi) Apply args [Succ Zero;n;f;u;v] 2 EF;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_node TPi) Apply args [Succ Zero;n;f;u;v] 3 EU;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_node TPi) Apply args [Succ Zero;n;f;u;v] 4 EV.
   eapply neutral;[relax PM|relax PB|relax PV| |relax PF|relax PU].
   eapply transitivity;[apply symmetry;exact EV|apply ArithmeticBinaryConstructors.binary_equal;assumption]. }
 split;[|]. 
 { under_rule 5 (raw_bound P) G M MW B F U V.
   let args:=constr:([Var 0;Var 1;binary TApp (Var 2) (Var 3);Var 4;binary TApp (binary TApp (Var 2) (Var 3)) (Var 4)]) in
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_node TApp) Apply args [Succ Zero;n;f;u;v] 0 ER;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_node TApp) Apply args [Succ Zero;n;f;u;v] 1 EN;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_node TApp) Apply args [Succ Zero;n;f;u;v] 2 EF;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_node TApp) Apply args [Succ Zero;n;f;u;v] 3 EU;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_node TApp) Apply args [Succ Zero;n;f;u;v] 4 EV.
   eapply neutral;[relax PM|relax PB|relax PV| |relax PF|relax PU].
   eapply transitivity;[apply symmetry;exact EV|apply ArithmeticBinaryConstructors.binary_equal;assumption]. }
 split;[|]. 
 { under_rule 6 (raw_bound P) G M MW B F U V.
   let args:=constr:([Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5]) in
   ArithmeticWorkerBodyZeroProjection.argument_at apply_beta Apply args [Succ Zero;n;f;u;v] 0 ER;
   ArithmeticWorkerBodyZeroProjection.argument_at apply_beta Apply args [Succ Zero;n;f;u;v] 1 EN;
   ArithmeticWorkerBodyZeroProjection.argument_at apply_beta Apply args [Succ Zero;n;f;u;v] 2 EF;
   ArithmeticWorkerBodyZeroProjection.argument_at apply_beta Apply args [Succ Zero;n;f;u;v] 3 EU;
   ArithmeticWorkerBodyZeroProjection.argument_at apply_beta Apply args [Succ Zero;n;f;u;v] 4 EV.
   ArithmeticWorkerBodyZeroProjection.recursive_at apply_beta 0 SubstituteForm [Var 0;Zero;Var 1;Var 3;Var 4;Var 5] sub.
   eapply (contract _ (up_parameters 6 P) (up 6 H) (Var 1) _ _ _ (Var 2) (Var 3) (Var 4));
   [relax PM|relax PW|relax PB|eapply ArithmeticBoundedTermNodes.transport;[apply symmetry;exact EF|relax PF]|
   eapply ArithmeticBoundedTermNodes.transport;[apply symmetry;exact EU|relax PU]|].
   eapply ArithmeticFactTransport.transport;[|exact sub].
   split;[eapply imp_elim;[apply arithmetic,successor_injective|exact ER]|].
   do 4 (split;[apply eq_reflexivity|]);split;[exact EV|exact tt]. }
 exact tt.
Defined.
End ArithmeticWorkerBodyRankOneApply.
Print Assumptions ArithmeticWorkerBodyRankOneApply.apply_one.
