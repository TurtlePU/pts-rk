(** Constructor views of the literal counted worker, with its final count
    field retained. Only incompatible annotated source tags are pruned. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticRelativeHornActions ArithmeticRelativeArgumentPruning
 ArithmeticRelativeHornCases ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts ArithmeticHereditaryInversion.
Module ArithmeticWorkerWorkInversion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeArgumentPruning.ArithmeticRelativeArgumentPruning ArithmeticWorkerWorkProgram.ArithmeticWorkerWorkProgram
 ArithmeticWorkerWorkFacts.ArithmeticWorkerWorkFacts.
Definition replace_cases tag:=match tag with
 |TSort=>[replace_sort]|TVar=>[replace_variable]|TPi=>[replace_binder TPi]
 |TLam=>[replace_binder TLam]|TApp=>[replace_application]|_=>[] end.
Definition apply_cases tag:=match tag with
 |TSort=>[apply_leaf TSort]|TVar=>[apply_leaf TVar]|TPi=>[apply_node TPi]
 |TApp=>[apply_node TApp]|TLam=>[apply_beta]|_=>[] end.
Definition replace_plan tag : plan (slot Replace) 3 tag (selected Replace) (replace_cases tag).
Proof. destruct tag;unfold selected,replace_cases;ArithmeticHereditaryInversion.build_plan. Defined.
Definition apply_plan tag : plan (slot Apply) 2 tag (selected Apply) (apply_cases tag).
Proof. destruct tag;unfold selected,apply_cases;ArithmeticHereditaryInversion.build_plan. Defined.
Definition replace_invert G tag V R m T n r k E t u w
 (HM:derives G (model V R m T n)) (HF:derives G (fact T n Replace [r;k;E;unary tag t;u] w)) :
 derives G (program_at (replace_cases tag) V R m T n (query Replace [r;k;E;unary tag t;u] w)).
Proof. eapply prune;[apply replace_plan|reflexivity|exact (invert G Replace V R m T n _ w HM HF)]. Defined.
Definition apply_invert G tag V R m T n r k f u v w
 (HM:derives G (model V R m T n)) (HF:derives G (fact T n Apply [r;k;unary tag f;u;v] w)) :
 derives G (program_at (apply_cases tag) V R m T n (query Apply [r;k;unary tag f;u;v] w)).
Proof. eapply prune;[apply apply_plan|reflexivity|exact (invert G Apply V R m T n _ w HM HF)]. Defined.
End ArithmeticWorkerWorkInversion.
Print Assumptions ArithmeticWorkerWorkInversion.replace_invert.
Print Assumptions ArithmeticWorkerWorkInversion.apply_invert.
