(** Copy a specified argument decoration at the selected variable. De Bruijn
    lifting changes the cutoff under binders and leaves the argument stamp
    fixed. Every retained grade is taken from the original stamp. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticFiniteComprehension ArithmeticFiniteLeastRelation ArithmeticFiniteSetActions ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornConstruction ArithmeticRelativeHornCases ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticHornInstanceSyntax ArithmeticLocalAssignments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticNormalConstructors ArithmeticRankedRedexProgram ArithmeticSelectedStampProgram.
Module ArithmeticStampCopyProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution.ArithmeticLeastModelSubstitution ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.

Definition query n k t l a:=invoke Context [n;k;t;l;a].
Definition copied Z V n k t l a:=ArithmeticCheckerFacts.fact Z (Succ V) Context [n;k;t;l;a].
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation app:=ArithmeticRankedRedexProgram.app_stamp.
Notation kind:=ArithmeticSelectedStampProgram.kind.
Notation SortLeaf:=ArithmeticSelectedStampProgram.SortLeaf.
Notation VarLeaf:=ArithmeticSelectedStampProgram.VarLeaf.
Notation Binder:=ArithmeticSelectedStampProgram.Binder.
Notation AppNode:=ArithmeticSelectedStampProgram.AppNode.
Definition source:=ArithmeticSelectedStampProgram.source.
Definition stamp q (s:nat->term):=match q with
 | SortLeaf=>Zero|VarLeaf _=>s 7
 | Binder _=>bind (s 7) (s 8) (s 5) (s 6)|AppNode=>app (s 7) (s 5) (s 6) end.
Definition result q (s:nat->term):=match q with
 | SortLeaf=>Zero|VarLeaf Datatypes.Eq=>s 0|VarLeaf _=>s 7
 | Binder _=>bind (s 7) (s 8) (s 9) (s 10)|AppNode=>app (s 7) (s 9) (s 10) end.
Definition child:=ArithmeticSelectedStampProgram.child.
Definition index_for:=ArithmeticSelectedStampProgram.index_for.
Definition tests_for:=ArithmeticSelectedStampProgram.tests_for.
Definition clause q:=let h:=query (Var 0) (Var 1) (source q Var) (stamp q Var) (result q Var) in
 match q with
 | SortLeaf=>Rule {|head:=h;premises:=[];guards:=[]|} 0
 | VarLeaf o=>Rule {|head:=h;premises:=[invoke Natural [Var 3;index_for o Var]];guards:=tests_for o Var|} 0
 | _=>Rule {|head:=h;premises:=[query (Var 0) (Var 1) (Var 3) (Var 5) (Var 9);
       query (Var 0) (child q (Var 1)) (Var 4) (Var 6) (Var 10)];guards:=[]|} 2 end.
Definition kinds:=[SortLeaf;VarLeaf Datatypes.Eq;VarLeaf Lt;VarLeaf Gt;Binder false;Binder true;AppNode].
Definition program:=map clause kinds.
Definition model V R m Z:=least (operator program (shift_term V) (shift_term R) (shift_term m)) Z (Succ V).
Lemma model_rename V R m Z f:rename_formula f (model V R m Z)=model (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f Z).
Proof. unfold model;rewrite least_rename,operator_rename;reflexivity. Qed.
Lemma model_subst V R m Z f:subst_formula f (model V R m Z)=model (subst_term f V) (subst_term f R) (subst_term f m) (subst_term f Z).
Proof. unfold model;rewrite least_subst,relative_operator_subst;reflexivity. Qed.

Lemma copied_rename Z V n k t l a f:rename_formula f (copied Z V n k t l a)=copied (rename_term f Z) (rename_term f V) (rename_term f n) (rename_term f k) (rename_term f t) (rename_term f l) (rename_term f a).
Proof. unfold copied;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma copied_subst Z V n k t l a f:subst_formula f (copied Z V n k t l a)=copied (subst_term f Z) (subst_term f V) (subst_term f n) (subst_term f k) (subst_term f t) (subst_term f l) (subst_term f a).
Proof. unfold copied;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Theorem exists_model G V R m:derives G (BEx (capacity (Succ V)) (model (shift_term V) (shift_term R) (shift_term m) (Var 0))).
Proof. pose proof (construct_least G (operator program (shift_term V) (shift_term R) (shift_term m)) (Succ V) (operator_bounded _ _ _ _)) as H;unfold ArithmeticPositiveActions.insert in H;rewrite (operator_rename program V R m Datatypes.S) in H;exact H. Qed.

Definition cases G V R m Z n k t l a X (M:derives G (model V R m Z)) (E:derives G (copied Z V n k t l a))
 (D:ArithmeticRelativeHornCases.branches program G V R m Z (Succ V) (query n k t l a) X):derives G X.
Proof. eapply ArithmeticRelativeHornCases.run;[exact D|eapply ArithmeticRelativeHornCases.member_instance;[exact M|eapply and_left;exact E|eapply and_right;exact E]]. Defined.
End ArithmeticStampCopyProgram.
Print Assumptions ArithmeticStampCopyProgram.exists_model.
