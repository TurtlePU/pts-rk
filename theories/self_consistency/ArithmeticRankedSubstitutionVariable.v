(** Exactly two interfaces can leave an original variable under the literal
    Substitute rule: a variable or the selected argument at its decoded index. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerRules ArithmeticCheckerFacts ArithmeticHornCases ArithmeticClauseArguments ArithmeticConstructorInversion ArithmeticSubstitutionVariableCases ArithmeticArgumentPruning ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticSourceModelWitnesses.
Module ArithmeticRankedSubstitutionVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerRules.ArithmeticCheckerRules ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticSubstitutionVariableCases.ArithmeticSubstitutionVariableCases.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition indices G W R k x c u X (M:derives G (model W R (Succ W))) (H:derives G (fact R (Succ W) Substitute [k;x;unary TVar c;u]))
 (copied:forall K f (higher:bool) i name,ext G K f->derives K (fact (rename_term f R) (Succ(rename_term f W)) Natural [rename_term f c;if higher then Succ i else i])->derives K (if higher then Le (rename_term f k) i else Le (Succ i) (rename_term f k))->derives K (fact (rename_term f R) (Succ(rename_term f W)) Natural [name;i])->derives K (Eq (rename_term f u) (unary TVar name))->derives K (rename_formula f X))
 (selected:forall K f,ext G K f->derives K (fact (rename_term f R) (Succ(rename_term f W)) Natural [rename_term f c;rename_term f k])->derives K (Eq (rename_term f x) (rename_term f u))->derives K (rename_formula f X)):derives G X.
Proof.
 eapply run;[|exact (ArithmeticConstructorInversion.substitution_invert G TVar W R (Succ W) k x c u M H)];split;[|split;[|split;[|exact tt]]];unfold branch,raise.
 - match goal with |-derives ?K _=>let cl:=constr:(clause Below) in let target:=constr:(invoke Substitute [k;x;unary TVar c;u]) in
 let args:=constr:(argument K cl R (Succ W) Substitute [Var 0;Var 1;unary TVar (Var 2);output Below] [k;x;unary TVar c;u]) in
 pose proof (args 0 (head_exact Below) (here _ _)) as ek;pose proof (args 2 (head_exact Below) (here _ _)) as ec;
 pose proof (ArithmeticClauseArguments.tests K cl R (Succ W) target (here _ _)) as tests0;pose proof (input_fact K Below R (Succ W) target (here _ _)) as num end.
 cbn [nth] in ec;unfold up in ec;rewrite ArithmeticArgumentPruning.unary_rename in ec.
 eapply (copied _ (fun i=>4+i) false (Var 3) (Var 2));[apply ArithmeticSourceModelWitnesses.under_block|eapply ArithmeticFactTransport.transport;[|exact num];split;[eapply ArithmeticTreeDeductions.unary_injective;exact ec|split;[apply eq_reflexivity|exact tt]]| |exact num|apply symmetry;exact (output_equation _ Below R (Succ W) k x c u (here _ _))].
 eapply ArithmeticOrderDeductions.right_equality;[exact ek|exact (and_left _ _ _ tests0)].

 - match goal with |-derives ?K _=>
   let args:=constr:(argument K subst_selected R (Succ W) Substitute [Var 0;Var 1;unary TVar (Var 2);Var 1] [k;x;unary TVar c;u]) in
   pose proof (args 0 eq_refl (here _ _)) as ek;pose proof (args 1 eq_refl (here _ _)) as ex;pose proof (args 2 eq_refl (here _ _)) as ec;pose proof (output_equation K Selected R (Succ W) k x c u (here _ _)) as eu;pose proof (input_fact K Selected R (Succ W) _ (here _ _)) as num end.
   cbn [nth] in ec;unfold up in ec;rewrite ArithmeticArgumentPruning.unary_rename in ec.
   eapply (selected _ (fun i=>3+i));[apply ArithmeticSourceModelWitnesses.under_block|eapply ArithmeticFactTransport.transport;[|exact num];split;[eapply ArithmeticTreeDeductions.unary_injective;exact ec|split;[exact ek|exact tt]]|eapply transitivity;[apply symmetry;exact ex|exact eu]].
 - match goal with |-derives ?K _=>let cl:=constr:(clause Above) in let target:=constr:(invoke Substitute [k;x;unary TVar c;u]) in
 let args:=constr:(argument K cl R (Succ W) Substitute [Var 0;Var 1;unary TVar (Var 2);output Above] [k;x;unary TVar c;u]) in
 pose proof (args 0 (head_exact Above) (here _ _)) as ek;pose proof (args 2 (head_exact Above) (here _ _)) as ec;
 pose proof (ArithmeticClauseArguments.tests K cl R (Succ W) target (here _ _)) as tests0;pose proof (input_fact K Above R (Succ W) target (here _ _)) as num;pose proof (ArithmeticClauseArguments.premise K cl R (Succ W) target 2 Natural [Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as val end.
 cbn [nth] in ec;unfold up in ec;rewrite ArithmeticArgumentPruning.unary_rename in ec.
 eapply (copied _ (fun i=>5+i) true (Var 4) (Var 3));[apply ArithmeticSourceModelWitnesses.under_block|eapply ArithmeticFactTransport.transport;[|exact num];split;[eapply ArithmeticTreeDeductions.unary_injective;exact ec|split;[apply eq_reflexivity|exact tt]]| |exact val|apply symmetry;exact (output_equation _ Above R (Succ W) k x c u (here _ _))].
 eapply ArithmeticOrderDeductions.left_equality;[exact ek|exact (and_left _ _ _ tests0)].

Defined.
Definition observe G W R k x c u X (M:derives G (model W R (Succ W))) (H:derives G (fact R (Succ W) Substitute [k;x;unary TVar c;u]))
 (copied:forall K f (higher:bool) i name,ext G K f->derives K (fact (rename_term f R) (Succ(rename_term f W)) Natural [rename_term f c;i])->derives K (if higher then Le (Succ (rename_term f k)) i else Le (Succ i) (rename_term f k))->derives K (Eq (rename_term f u) (unary TVar name))->derives K (rename_formula f X))
 (selected:forall K f,ext G K f->derives K (fact (rename_term f R) (Succ(rename_term f W)) Natural [rename_term f c;rename_term f k])->derives K (Eq (rename_term f x) (rename_term f u))->derives K (rename_formula f X)):derives G X.
Proof. eapply indices;[exact M|exact H| |exact selected]. intros K f h i n mv N C V E;destruct h;[exact (copied K f true (Succ i) n mv N (ArithmeticSuccessorDeductions.successor_monotone _ _ _ C) E)|exact (copied K f false i n mv N C E)]. Defined.
Definition view G W R k x c u X (M:derives G (model W R (Succ W))) (H:derives G (fact R (Succ W) Substitute [k;x;unary TVar c;u]))
 (copied:forall K f name,ext G K f->derives K (Eq (rename_term f u) (unary TVar name))->derives K (rename_formula f X))
 (selected:forall K f,ext G K f->derives K (fact (rename_term f R) (Succ(rename_term f W)) Natural [rename_term f c;rename_term f k])->derives K (Eq (rename_term f x) (rename_term f u))->derives K (rename_formula f X)):derives G X.
Proof. eapply observe;[exact M|exact H|intros J f higher i name m N B O;exact (copied J f name m O)|exact selected]. Defined.
End ArithmeticRankedSubstitutionVariable.
Print Assumptions ArithmeticRankedSubstitutionVariable.observe.
Print Assumptions ArithmeticRankedSubstitutionVariable.view.
