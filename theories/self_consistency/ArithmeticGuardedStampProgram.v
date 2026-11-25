(** Every binder in a decorated term checks its own index-zero occurrences
    at its stamped domain grade. The child terms share their literal stamps. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticFiniteComprehension ArithmeticFiniteLeastRelation ArithmeticFiniteSetActions ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornConstruction ArithmeticRelativeHornCases ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticHornInstanceSyntax ArithmeticLocalAssignments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticNormalConstructors ArithmeticRankedRedexProgram ArithmeticSelectedStampProgram.
Module ArithmeticGuardedStampProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution.ArithmeticLeastModelSubstitution ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.


Inductive kind:=Leaf (var:bool)|Binder (lam:bool)|ApplyNode.
Definition shape q:=match q with
 |Leaf false=>ArithmeticSelectedStampProgram.SortLeaf|Leaf true=>ArithmeticSelectedStampProgram.VarLeaf Gt
 |Binder lam=>ArithmeticSelectedStampProgram.Binder lam|ApplyNode=>ArithmeticSelectedStampProgram.AppNode end.
Definition source q:=ArithmeticSelectedStampProgram.source (shape q).
Definition stamp q:=ArithmeticSelectedStampProgram.stamp (shape q).
Definition query n t l:=invoke Context [n;t;l].
Definition guarded Z V n t l:=ArithmeticCheckerFacts.fact Z (Succ V) Context [n;t;l].
Definition clause q:=let h:=query (Var 0) (source q Var) (stamp q Var) in match q with
 | Leaf _=>Rule {|head:=h;premises:=[];guards:=[]|} 0
 | Binder _=>Rule {|head:=h;premises:=[query (Var 0) (Var 3) (Var 5);query (Succ (Var 0)) (Var 4) (Var 6);
   ArithmeticSelectedStampProgram.query (Succ (Var 0)) Zero (Var 4) (Var 6) (Var 8)];guards:=[]|} 2
 | ApplyNode=>Rule {|head:=h;premises:=[query (Var 0) (Var 3) (Var 5);query (Var 0) (Var 4) (Var 6)];guards:=[]|} 2 end.
Definition kinds:=[Leaf false;Leaf true;Binder false;Binder true;ApplyNode].
Definition program:=map clause kinds.
Definition model V R m Z:=least (operator program (shift_term V) (shift_term R) (shift_term m)) Z (Succ V).
Lemma model_rename V R m Z f:rename_formula f (model V R m Z)=model (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f Z).
Proof. unfold model;rewrite least_rename,operator_rename;reflexivity. Qed.
Lemma model_subst V R m Z f:subst_formula f (model V R m Z)=model (subst_term f V) (subst_term f R) (subst_term f m) (subst_term f Z).
Proof. unfold model;rewrite least_subst,relative_operator_subst;reflexivity. Qed.


Lemma guarded_rename Z V n t l f:rename_formula f (guarded Z V n t l)=guarded (rename_term f Z) (rename_term f V) (rename_term f n) (rename_term f t) (rename_term f l).
Proof. unfold guarded;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma guarded_subst Z V n t l f:subst_formula f (guarded Z V n t l)=guarded (subst_term f Z) (subst_term f V) (subst_term f n) (subst_term f t) (subst_term f l).
Proof. unfold guarded;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Theorem exists_model G V R m:derives G (BEx (capacity (Succ V)) (model (shift_term V) (shift_term R) (shift_term m) (Var 0))).
Proof. pose proof (construct_least G (operator program (shift_term V) (shift_term R) (shift_term m)) (Succ V) (operator_bounded _ _ _ _)) as H;unfold ArithmeticPositiveActions.insert in H;rewrite (operator_rename program V R m Datatypes.S) in H;exact H. Qed.


End ArithmeticGuardedStampProgram.
Print Assumptions ArithmeticGuardedStampProgram.exists_model.
