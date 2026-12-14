(** Recover the actual source fact retained by every counted-worker clause.
    No semantic operation is assumed from a numerical work bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts ArithmeticWorkerWorkBounds ArithmeticHornProofs ArithmeticCheckerProgram.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryFacts ArithmeticCallArguments ArithmeticCheckerFacts ArithmeticArgumentPruning.
Module ArithmeticWorkerWorkSource.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHornProofs.ArithmeticHornProofs ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Definition source_branch G V R m T op xs w rule ys q
 (HL:length xs=length ys)
 (HE:ArithmeticHornProofs.head (body rule)=ArithmeticWorkerWorkProgram.query op ys (Succ q))
 (HX:0<length (external rule))
 (HX0:nth 0 (external rule) Zero=ArithmeticWorkerWorkProgram.source op ys) :
 branch rule G V R m T (Succ V) (ArithmeticWorkerWorkProgram.query op xs w)
 (ArithmeticHereditaryFacts.fact R m (ArithmeticWorkerWorkProgram.original op) xs).
Proof.
 unfold branch,ArithmeticQuantifierBlocks.raise;rewrite ArithmeticHereditaryFacts.fact_rename.
 eapply (ArithmeticCallArguments.facts_equal _ _ _ _ ys).
 - rewrite length_map;exact (eq_sym HL).
 - intros i Hi;rewrite ArithmeticArgumentPruning.nth_rename.
   match goal with |-derives ?D _=>
   pose proof (argument D rule R m T (Succ V) (ArithmeticWorkerWorkProgram.slot op)
   (ys++[Succ q]) (xs++[w]) i HE (here _ _)) as EQ end.
   rewrite !app_nth1 in EQ by lia;exact EQ.
 - exact (external_premise _ rule R m T (Succ V) (ArithmeticWorkerWorkProgram.query op xs w)
   0 (ArithmeticWorkerWorkProgram.slot op) ys HX HX0 (here _ _)).
Defined.
Definition source_fact G V R m T op xs w
 (HL:length xs=ArithmeticWorkerWorkBounds.arity op)
 (HM:derives G (ArithmeticWorkerWorkFacts.model V R m T (Succ V)))
 (HF:derives G (ArithmeticWorkerWorkFacts.fact T (Succ V) op xs w)) :
 derives G (ArithmeticHereditaryFacts.fact R m (ArithmeticWorkerWorkProgram.original op) xs).
Proof.
 eapply ArithmeticWorkerWorkFacts.cases;[|exact HM|exact HF].
 destruct op.
 - split;[eapply (source_branch _ _ _ _ _ ArithmeticWorkerWorkProgram.Replace xs w (ArithmeticWorkerWorkProgram.replace_sort) [Var 0;Var 1;Var 2;unary TSort (Var 3);unary TSort (Var 3)] (Zero));[exact HL|reflexivity|cbn;lia|reflexivity]|].
   split;[eapply (source_branch _ _ _ _ _ ArithmeticWorkerWorkProgram.Replace xs w (ArithmeticWorkerWorkProgram.replace_variable) [Var 0;Var 1;Var 2;unary TVar (Var 3);Var 5] (Zero));[exact HL|reflexivity|cbn;lia|reflexivity]|].
   split;[eapply (source_branch _ _ _ _ _ ArithmeticWorkerWorkProgram.Replace xs w (ArithmeticWorkerWorkProgram.replace_binder TPi) [Var 0;Var 1;Var 2;binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)] (Add (Var 8) (Var 9)));[exact HL|reflexivity|cbn;lia|reflexivity]|].
   split;[eapply (source_branch _ _ _ _ _ ArithmeticWorkerWorkProgram.Replace xs w (ArithmeticWorkerWorkProgram.replace_binder TLam) [Var 0;Var 1;Var 2;binary TLam (Var 3) (Var 4);binary TLam (Var 5) (Var 6)] (Add (Var 8) (Var 9)));[exact HL|reflexivity|cbn;lia|reflexivity]|].
   split;[eapply (source_branch _ _ _ _ _ ArithmeticWorkerWorkProgram.Replace xs w (ArithmeticWorkerWorkProgram.replace_application) [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] (Add (Add (Var 8) (Var 9)) (Var 10)));[exact HL|reflexivity|cbn;lia|reflexivity]|].
   exact tt.
 - split;[eapply (source_branch _ _ _ _ _ ArithmeticWorkerWorkProgram.Apply xs w (ArithmeticWorkerWorkProgram.apply_leaf TSort) [Var 0;Var 1;unary TSort (Var 2);Var 3;binary TApp (unary TSort (Var 2)) (Var 3)] (Zero));[exact HL|reflexivity|cbn;lia|reflexivity]|].
   split;[eapply (source_branch _ _ _ _ _ ArithmeticWorkerWorkProgram.Apply xs w (ArithmeticWorkerWorkProgram.apply_leaf TVar) [Var 0;Var 1;unary TVar (Var 2);Var 3;binary TApp (unary TVar (Var 2)) (Var 3)] (Zero));[exact HL|reflexivity|cbn;lia|reflexivity]|].
   split;[eapply (source_branch _ _ _ _ _ ArithmeticWorkerWorkProgram.Apply xs w (ArithmeticWorkerWorkProgram.apply_node TPi) [Var 0;Var 1;binary TPi (Var 2) (Var 3);Var 4;binary TApp (binary TPi (Var 2) (Var 3)) (Var 4)] (Zero));[exact HL|reflexivity|cbn;lia|reflexivity]|].
   split;[eapply (source_branch _ _ _ _ _ ArithmeticWorkerWorkProgram.Apply xs w (ArithmeticWorkerWorkProgram.apply_node TApp) [Var 0;Var 1;binary TApp (Var 2) (Var 3);Var 4;binary TApp (binary TApp (Var 2) (Var 3)) (Var 4)] (Zero));[exact HL|reflexivity|cbn;lia|reflexivity]|].
   split;[eapply (source_branch _ _ _ _ _ ArithmeticWorkerWorkProgram.Apply xs w (ArithmeticWorkerWorkProgram.apply_beta) [Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5] (Var 6));[exact HL|reflexivity|cbn;lia|reflexivity]|].
   exact tt.
 - split;[eapply (source_branch _ _ _ _ _ ArithmeticWorkerWorkProgram.Substitute xs w (ArithmeticWorkerWorkProgram.substitute) [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5] (Var 7));[exact HL|reflexivity|cbn;lia|reflexivity]|].
   exact tt.
Defined.
End ArithmeticWorkerWorkSource.
Print Assumptions ArithmeticWorkerWorkSource.source_fact.
