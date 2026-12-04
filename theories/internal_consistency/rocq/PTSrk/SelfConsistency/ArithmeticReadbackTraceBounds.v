(** Actual numeric root bounds extracted from arbitrary accepted trace facts.
    These are the graph's literal guards, not native semantic assumptions. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticTraceSyntax ArithmeticFormulaActions ArithmeticPairEnvelope ArithmeticCallEnvelope
 ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticReadbackTraceProgram.
Module ArithmeticReadbackTraceBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTraceSyntax.ArithmeticTraceSyntax ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticReadbackTraceProgram.ArithmeticReadbackTraceProgram.
Definition bounds e n t u:=And (envelope e n) (And (envelope e t) (envelope e u)).
Lemma bounds_bounded e n t u : bounded (bounds e n t u).
Proof. repeat constructor. Qed.
Lemma bounds_rename e n t u f : rename_formula f (bounds e n t u)=
 bounds (rename_term f e) (rename_term f n) (rename_term f t) (rename_term f u).
Proof. unfold bounds;cbn [rename_formula];rewrite !envelope_rename;reflexivity. Qed.
Definition envelope_equal G e f x y (EE:derives G (Eq e f)) (EX:derives G (Eq x y))
 (HB:derives G (envelope e x)) : derives G (envelope f y).
Proof. eapply left_equality;[apply addition_left;exact EX|].
 eapply right_equality;[apply exponential;exact EE|exact HB]. Defined.
Definition root_branch G r normal V T m H e n t d u args rest
 (EH:head (body r)=invoke (slot normal) args)
 (EG:guards (body r)=root_guards (nth 0 args Zero) (nth 1 args Zero) (nth 2 args Zero) (nth 4 args Zero)++rest) :
 branch r G V T m H (Succ V) (query normal e n t d u) (bounds e n t u).
Proof.
 unfold branch,raise;rewrite bounds_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C r T m H (Succ V) (slot normal) args [e;n;t;d;u] 0 EH (here _ _)) as EE;
  pose proof (argument C r T m H (Succ V) (slot normal) args [e;n;t;d;u] 1 EH (here _ _)) as EN;
  pose proof (argument C r T m H (Succ V) (slot normal) args [e;n;t;d;u] 2 EH (here _ _)) as ET;
  pose proof (argument C r T m H (Succ V) (slot normal) args [e;n;t;d;u] 4 EH (here _ _)) as EU;
  pose proof (ArithmeticRelativeHornArguments.tests C r T m H (Succ V) (query normal e n t d u) (here _ _)) as HG
 end.
 unfold ArithmeticClauseInvariant.tests in HG;rewrite EG in HG.
 cbn [root_guards app map constraint_formula envelope_guard conjunction functional] in HG.
 apply and_intro;[eapply envelope_equal;[exact EE|exact EN|eapply and_left;exact HG]|].
 apply and_intro;[eapply envelope_equal;[exact EE|exact ET|eapply and_left;eapply and_right;exact HG]|].
 eapply envelope_equal;[exact EE|exact EU|eapply and_left;eapply and_right;eapply and_right;exact HG].
Defined.
Definition root_bounds G normal V T m H e n t d u
 (HM:derives G (model V T m H)) (HF:derives G (fact V H normal e n t d u)) : derives G (bounds e n t u).
Proof.
 destruct normal;eapply cases;[|exact HM|exact HF| |exact HM|exact HF].
 - split;[eapply root_branch with (args:=[Var 0;Var 1;Var 2;unary StructuralCodes.CVar (Var 3);Var 4]) (rest:=[]);reflexivity|].
   split;[eapply root_branch with (args:=[Var 0;Var 1;binary StructuralCodes.TLam (Var 2) (Var 3);
    binary StructuralCodes.CAbstraction (Var 4) (Var 5);binary StructuralCodes.TLam (Var 6) (Var 7)]) (rest:=[]);reflexivity|].
   split;[eapply root_branch with (args:=[Var 0;Var 1;Var 2;binary StructuralCodes.CConversion (Var 3) (Var 4);Var 5])
    (rest:=[envelope_guard (Var 0) (Var 3);envelope_guard (Var 0) (Var 6)]);reflexivity|exact tt].
 - split;[eapply root_branch with (args:=[Var 0;Var 1;unary StructuralCodes.TSort (Var 2);atom StructuralCodes.TSort;unary StructuralCodes.TSort (Var 2)]) (rest:=[]);reflexivity|].
   split;[eapply root_branch with (args:=[Var 0;Var 1;unary StructuralCodes.TVar (Var 2);atom StructuralCodes.TVar;unary StructuralCodes.TVar (Var 2)]) (rest:=[]);reflexivity|].
   split;[eapply root_branch with (args:=[Var 0;Var 1;binary StructuralCodes.TPi (Var 2) (Var 3);
    binary StructuralCodes.TPi (Var 4) (Var 5);binary StructuralCodes.TPi (Var 6) (Var 7)]) (rest:=[]);reflexivity|].
   split;[eapply root_branch with (args:=[Var 0;Var 1;binary StructuralCodes.TApp (Var 2) (Var 3);
    binary StructuralCodes.TApp (Var 4) (Var 5);binary StructuralCodes.TApp (Var 6) (Var 7)]) (rest:=[]);reflexivity|exact tt].
Defined.
End ArithmeticReadbackTraceBounds.
Print Assumptions ArithmeticReadbackTraceBounds.root_bounds.
