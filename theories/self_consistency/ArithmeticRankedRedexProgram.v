(** A structural grade decoration of original raw terms. The explicit stamp
    records both children and the domain grade under a binder, so a later
    substitution must preserve the original occurrences of its variables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticFiniteComprehension ArithmeticFiniteLeastRelation ArithmeticFiniteSetActions ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornConstruction ArithmeticRelativeHornCases ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticHornInstanceSyntax ArithmeticLocalAssignments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticNormalConstructors.
Module ArithmeticRankedRedexProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution.ArithmeticLeastModelSubstitution ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation one:=(Succ Zero).
Definition query d n t s g h:=invoke Context [d;n;t;s;g;h].
Definition fact Z V d n t s g h:=ArithmeticCheckerFacts.fact Z (Succ V) Context [d;n;t;s;g;h].
Definition binder_stamp g a l r:=pair_term (pair_term g a) (pair_term l r).
Definition app_stamp g l r:=pair_term g (pair_term l r).
Definition stamp_leaf (var:bool) g:=if var then g else Zero.
Definition source_leaf var:=unary (ArithmeticNormalConstructors.leaf_tag var) (Var 2).
Definition leaf var:=let g:=stamp_leaf var (Var 3) in Rule {|head:=query (Var 0) (Var 1) (source_leaf var) g g Zero;premises:=[invoke Scope [Var 1;source_leaf var]];guards:=[]|} 0.
(** 0 d, 1 n, 2 and 3 raw children, 4 and 5 their decorations,
    6 and 7 their grades, 8 and 9 their head flags, 10 domain, 11 root. *)
Definition root (lam:bool):=if lam then Var 11 else Zero.
Definition binder (lam:bool):=let tag:=if lam then TLam else TPi in
 Rule {|head:=query (Var 0) (Var 1) (binary tag (Var 2) (Var 3)) (binder_stamp (root lam) (Var 10) (Var 4) (Var 5)) (root lam) (if lam then one else Zero);
 premises:=[query (Var 0) (Var 1) (Var 2) (Var 4) (Var 6) (Var 8);query (Var 0) (Succ (Var 1)) (Var 3) (Var 5) (Var 7) (Var 9)];
 guards:=if lam then [LessEq (Succ (Var 10)) (Var 11);LessEq (Var 7) (Var 11)] else []|} 2.
(** The function's actual syntactic head flag selects the contraction case.
    Only that case restricts its grade by the redex cap. *)
Definition application (redex:bool):=Rule {|head:=query (Var 0) (Var 1) (binary TApp (Var 2) (Var 3)) (app_stamp (Var 10) (Var 4) (Var 5)) (Var 10) Zero;
 premises:=[query (Var 0) (Var 1) (Var 2) (Var 4) (Var 6) (if redex then one else Zero);query (Var 0) (Var 1) (Var 3) (Var 5) (Var 7) (Var 8)];
 guards:=[LessEq (Succ (Var 7)) (Var 6);LessEq (Var 10) (Var 6)] ++ (if redex then [LessEq (Var 6) (Var 0)] else [])|} 2.
Inductive kind:=Leaf (var:bool)|Binder (lam:bool)|Application (redex:bool).
Definition clause k:=match k with Leaf v=>leaf v|Binder v=>binder v|Application v=>application v end.
Definition kinds:=[Leaf false;Leaf true;Binder false;Binder true;Application false;Application true].
Definition program:=map clause kinds.
Definition model V R m Z:=least (operator program (shift_term V) (shift_term R) (shift_term m)) Z (Succ V).
Lemma model_rename V R m Z f:rename_formula f (model V R m Z)=model (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f Z).
Proof. unfold model;rewrite least_rename,operator_rename;reflexivity. Qed.
Lemma model_subst V R m Z f:subst_formula f (model V R m Z)=model (subst_term f V) (subst_term f R) (subst_term f m) (subst_term f Z).
Proof. unfold model;rewrite least_subst,relative_operator_subst;reflexivity. Qed.
Lemma fact_rename Z V d n t s g h f:rename_formula f (fact Z V d n t s g h)=fact (rename_term f Z) (rename_term f V) (rename_term f d) (rename_term f n) (rename_term f t) (rename_term f s) (rename_term f g) (rename_term f h).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma fact_subst Z V d n t s g h f:subst_formula f (fact Z V d n t s g h)=fact (subst_term f Z) (subst_term f V) (subst_term f d) (subst_term f n) (subst_term f t) (subst_term f s) (subst_term f g) (subst_term f h).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Theorem exists_model G V R m:derives G (BEx (capacity (Succ V)) (model (shift_term V) (shift_term R) (shift_term m) (Var 0))).
Proof. pose proof (construct_least G (operator program (shift_term V) (shift_term R) (shift_term m)) (Succ V) (operator_bounded _ _ _ _)) as H;unfold ArithmeticPositiveActions.insert in H;rewrite (operator_rename program V R m Datatypes.S) in H;exact H. Qed.
Definition cases G V R m Z d n t s g h X (M:derives G (model V R m Z)) (E:derives G (fact Z V d n t s g h))
 (D:ArithmeticRelativeHornCases.branches program G V R m Z (Succ V) (query d n t s g h) X):derives G X.
Proof. eapply ArithmeticRelativeHornCases.run;[exact D|eapply ArithmeticRelativeHornCases.member_instance;[exact M|eapply and_left;exact E|eapply and_right;exact E]]. Defined.
End ArithmeticRankedRedexProgram.
Print Assumptions ArithmeticRankedRedexProgram.exists_model.
