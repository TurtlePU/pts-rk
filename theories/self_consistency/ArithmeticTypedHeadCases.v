(** The five possible subject constructors are read from the literal
    normalized typing rule and its guarded head equation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticSourceModelWitnesses ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticRelativeHornSyntax
 ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticHornProofs.
Module ArithmeticTypedHeadCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rn:=rename_term.
Local Abbreviation leaf_tag:=ArithmeticScopeConstructors.leaf_tag.
Definition cases G P n D t T F (M:derives G (conditions P)) (TY:derives G (typing P n D t T))
 (leaf:forall J f v a,ext G J f->derives J (Eq (rn f t)(unary (leaf_tag v) a))->derives J (rename_formula f F))
 (node:forall J f q a b,ext G J f->derives J (Eq (rn f t)(binary (tag q) a b))->derives J (rename_formula f F)):derives G F.
Proof.
 pose (W:=normal_bound P);pose (R:=syntax_table P);pose (d:=Succ(syntax_bound P));pose (Z:=normal_table P).
 eapply (ArithmeticNormalizedFacts.cases G Typing W R d Z (Succ W) [n;D;t;T]);[|exact (normal_model _ _ M)|exact TY].
 repeat split;try exact tt.
 all:match goal with |- ArithmeticRelativeHornCases.branch ?rule _ _ _ _ _ _ _ _=>
 let run args kind:=unfold ArithmeticRelativeHornCases.branch,ArithmeticQuantifierBlocks.raise;
 match goal with |-derives (?A::?C) _=>let l:=eval vm_compute in (ArithmeticClauseFormula.local_count (ArithmeticRelativeHornSyntax.body rule)) in
 pose (m:=ArithmeticSourceModelWitnesses.under_block l G W A);
 pose proof (ArithmeticRelativeHornArguments.argument (A::C) rule R d Z (Succ W) (slot Typing) args [n;D;t;T] 2 eq_refl (here _ _)) as e;
 first [eapply (leaf _ _ kind (Var 2) m)|eapply (node _ _ kind (Var 2)(Var 3) m)];apply symmetry;exact e end in
 lazymatch rule with
 |typing_sort=>run [Var 0;Var 1;unary TSort (Var 2);unary TSort (nc 0)] false
 |typing_variable=>run [Var 0;Var 1;unary TVar (Var 2);Var 4] true
 |typing_product=>run [Var 0;Var 1;binary TPi (Var 2)(Var 3);unary TSort (Var 10)] PiNode
 |typing_lambda=>run [Var 0;Var 1;binary TLam (Var 2)(Var 3);binary TPi (Var 4)(Var 5)] LamNode
 |typing_application=>run [Var 0;Var 1;binary TApp (Var 2)(Var 3);Var 6] AppNode
 end end.
Qed.
End ArithmeticTypedHeadCases.
Print Assumptions ArithmeticTypedHeadCases.cases.
