(** Both direct and retained insertions instantiate the same local typing rules. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFiniteSetActions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetReamount ArithmeticTypingOffsetOrigin ArithmeticTypedOffsetPrefix ArithmeticTypingOffsetTransport ArithmeticTypingOffsetHeads ArithmeticOffsetContextData
 ArithmeticTypingOffsetModels ArithmeticOffsetContextSyntax ArithmeticOffsetContextParameters ArithmeticLeastModelSubstitution ArithmeticPositiveSyntax ArithmeticHornModelSubstitution ArithmeticDigitSubstitution ArithmeticContextInsertionBounds ArithmeticFusedFutureTyping ArithmeticFusedFutureEntry ArithmeticFusedZeroSelection ArithmeticFusedFutureInsertions ArithmeticFusedFutureInsertionBinder ArithmeticFusedFutureInsertionEnvelope ArithmeticFixedOriginInterpretation ArithmeticNumericEnvelopes ArithmeticOffsetShiftEnvelopes ArithmeticOffsetContextBounds ArithmeticSuccessorDeductions ArithmeticFactTransport ArithmeticAdditionOrder ArithmeticOffsetContextInvariant ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticRawExponentBudget StructuralCodes ArithmeticFusedFutureGuardedWorld.
Module ArithmeticFusedFutureModalWorld.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.


Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module I:=ArithmeticFusedFutureInsertions.ArithmeticFusedFutureInsertions.
Module B:=ArithmeticFusedFutureInsertionBinder.ArithmeticFusedFutureInsertionBinder.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Inductive restriction:=Open|At (origin duration allowance:term).
Record parameters:=Setup {core:>Q.parameters; mode:restriction}.
Definition Plain A:=Setup A Open.
Definition Retained (a:W.parameters):=Setup (W.core a) (At (W.root a) (W.reach a) (W.price a)).
Implicit Type P:parameters.
Definition ren_mode g a:=match a with Open=>Open|At n d m=>At (rename_term g n) (rename_term g d) (rename_term g m) end.
Definition ren g P:=Setup (Q.rename_parameters g P) (ren_mode g (mode P)).
Definition up0 n:=ren (fun i=>n+i).
Local Abbreviation tr:=rename_term.
Local Abbreviation valid:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation out:=ArithmeticFusedFutureEntry.readout.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation sh:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation ctx P n D:=(fact (scope_table P) (Succ (scope_bound P)) Context [n;D]).
Definition guard P n A:=match mode P with Open=>Eq Zero Zero|At _ _ m=>And (Le n m) (Le A m) end.
Definition world P d T n D k E:=match mode P with Open=>I.world P d T n D k E|At a r m=>W.world (W.Parameters P a r m) d T n D k E end.
Definition possible P n D t A d T k E u V:=And (world P d T n D k E) (And (sh P k d t u) (sh P k d A V)).
Definition all P n D t A:=match mode P with Open=>I.all P n D t A|At a r m=>W.all (W.Parameters P a r m) n D t A end.

Lemma core_ren P g:Q.rename_parameters g (core P)=core (ren g P).
Proof. destruct P as [p [|a r m]];reflexivity. Qed.
Lemma guard_ren P n A g:rename_formula g (guard P n A)=guard (ren g P) (tr g n) (tr g A).
Proof. destruct P as [p [|a r m]];reflexivity. Qed.
Lemma world_ren P d T n D k E g:rename_formula g (world P d T n D k E)=world (ren g P) (tr g d) (tr g T) (tr g n) (tr g D) (tr g k) (tr g E).
Proof. destruct P as [p [|a r m]];[apply I.world_ren|apply W.world_ren]. Qed.
Lemma possible_ren P n D t A d T k E u V g:rename_formula g (possible P n D t A d T k E u V)=possible (ren g P) (tr g n) (tr g D) (tr g t) (tr g A) (tr g d) (tr g T) (tr g k) (tr g E) (tr g u) (tr g V).
Proof. unfold possible;cbn [rename_formula];rewrite world_ren,!ArithmeticTypingOffsetOrigin.offset_rename,!core_ren;reflexivity. Qed.
Lemma all_ren P n D t A g:rename_formula g (all P n D t A)=all (ren g P) (tr g n) (tr g D) (tr g t) (tr g A).
Proof. destruct P as [p [|a r m]];[apply I.all_ren|apply W.all_ren]. Qed.
Definition plain G P d T n D k E (w:derives G (world P d T n D k E)):derives G (I.world P d T n D k E).
Proof. destruct P as [p [|a r m]];[exact w|eapply and_right;exact w]. Defined.
Definition admissible G P d T n D k E (v:derives G (valid P)) (w:derives G (world P d T n D k E)):derives G (valid (ArithmeticTypingOffsetReamount.at_amount P d T)).
Proof. eapply B.admissible;[exact v|eapply plain;exact w]. Defined.
Definition grade_shift G P d T n D k E g i (v:derives G (valid P)) (w:derives G (world P d T n D k E))
 (sc:derives G (ctx P n D)) (hn:derives G (fact (src_original P) (Succ (src_bound P)) Natural [g;i])) (small:derives G (Le (unary StructuralCodes.TSort g) (src_bound P))):
 derives G (sh P k d (unary StructuralCodes.TSort g) (unary StructuralCodes.TSort g)).
Proof. eapply (B.grade_shift _ P d T n D k E g i);[exact v|apply plain,w|exact sc|exact hn|exact small]. Defined.
Definition extended G P d T n D k E A X (hp:derives G (valid P)) (w:derives G (world P d T n D k E))
 (next:derives G (I.world P d T (Succ n) (binary StructuralCodes.GExtend D A) (Succ k) (binary StructuralCodes.GExtend E X)))
 (scope:derives G (ctx P (Succ n) (binary StructuralCodes.GExtend D A))) (sh0:derives G (sh P k d A X)) (size:derives G (guard P n A)):
 derives G (world P d T (Succ n) (binary StructuralCodes.GExtend D A) (Succ k) (binary StructuralCodes.GExtend E X)).
Proof. destruct P as [p [|a r m]];[exact next|eapply W.lift;[exact hp|exact w|exact next|exact scope|exact sh0|eapply and_left;exact size|eapply and_right;exact size]]. Defined.
Definition use G P n D t A d T k E u V (prior:derives G (all P n D t A)) (ask:derives G (possible P n D t A d T k E u V)):derives G (ty (out P) (Add n d) E u V).
Proof. destruct P as [p [|a r m]];[exact (I.use _ p n D t A d T k E u V prior ask)|exact (W.use _ (W.Parameters p a r m) n D t A d T k E u V prior ask)]. Defined.
Definition introduce G P n D t A
 (run:derives (possible (up0 6 P) (up 6 n) (up 6 D) (up 6 t) (up 6 A) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)::
 ArithmeticBoundedQuantifierBlocks.context 6 (I.box P) G)
 (ty (out (up0 6 P)) (Add (up 6 n) (Var 5)) (Var 2) (Var 1) (Var 0))):derives G (all P n D t A).
Proof. destruct P as [p [|a r m]];apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;exact run. Defined.
End ArithmeticFusedFutureModalWorld.
Print Assumptions ArithmeticFusedFutureModalWorld.extended.
