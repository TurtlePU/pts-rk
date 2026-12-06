(** Constructor views of the actual finite hereditary graph. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticRelativeArgumentPruning ArithmeticHereditaryProgram ArithmeticHereditaryFacts.
Module ArithmeticHereditaryInversion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeArgumentPruning.ArithmeticRelativeArgumentPruning
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts.
Ltac build_plan:=lazymatch goal with
| |-plan _ _ _ [] []=>apply done
| |-plan _ _ _ (?r::?P) (?s::?Q)=>
  tryif constr_eq r s then (apply keep;build_plan)
  else (eapply discard;[reflexivity|reflexivity|discriminate|build_plan])
| |-plan _ _ _ (_::_) []=>eapply discard;[reflexivity|reflexivity|discriminate|build_plan]
end.
Definition replace_cases tag:=match tag with
|TSort=>[replace_sort]|TVar=>[replace_variable]|TPi=>[replace_binder TPi]
|TLam=>[replace_binder TLam]|TApp=>[replace_application]|_=>[] end.
Definition apply_cases tag:=match tag with
|TSort=>[apply_leaf TSort]|TVar=>[apply_leaf TVar]|TPi=>[apply_node TPi]
|TApp=>[apply_node TApp]|TLam=>[apply_beta]|_=>[] end.
Definition replace_plan tag : plan (slot Replace) 3 tag (selected Replace) (replace_cases tag).
Proof. destruct tag;unfold selected,replace_cases;build_plan. Defined.
Definition apply_plan tag : plan (slot Apply) 2 tag (selected Apply) (apply_cases tag).
Proof. destruct tag;unfold selected,apply_cases;build_plan. Defined.
Definition replace_invert G tag V R m T n r k E t u (HL:derives G (model V R m T n))
  (HF:derives G (fact T n Replace [r;k;E;unary tag t;u])) :
  derives G (program_at (replace_cases tag) V R m T n (query Replace [r;k;E;unary tag t;u])).
Proof. eapply prune;[apply replace_plan|reflexivity|exact (invert G Replace V R m T n _ HL HF)]. Defined.
Definition apply_invert G tag V R m T n r k f u v (HL:derives G (model V R m T n))
  (HF:derives G (fact T n Apply [r;k;unary tag f;u;v])) :
  derives G (program_at (apply_cases tag) V R m T n (query Apply [r;k;unary tag f;u;v])).
Proof. eapply prune;[apply apply_plan|reflexivity|exact (invert G Apply V R m T n _ HL HF)]. Defined.
Definition zero_rejects_lambda G V R m T n k a b u v (HL:derives G (model V R m T n))
  (HF:derives G (fact T n Apply [Zero;k;binary TLam a b;u;v])) : derives G Bot.
Proof.
  eapply run;[|exact (apply_invert G TLam V R m T n Zero k _ u v HL HF)].
  split;[|exact tt].
  unfold branch,raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C apply_beta R m T n (slot Apply)
      [Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5]
      [Zero;k;binary TLam a b;u;v] 0 eq_refl (here _ _)) as HE end.
  cbn [nth up rename_term] in HE.
  eapply imp_elim;[apply arithmetic,successor_nonzero|exact HE].
Defined.
End ArithmeticHereditaryInversion.
Print Assumptions ArithmeticHereditaryInversion.replace_invert.
Print Assumptions ArithmeticHereditaryInversion.apply_invert.
Print Assumptions ArithmeticHereditaryInversion.zero_rejects_lambda.
