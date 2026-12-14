(** Eliminate a real Scope row into its physical constructor, including
    the decoded numeral for a leaf and both scoped children for a node. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornCases
 ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticArgumentPruning ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticClauseArguments ArithmeticClauseFormula
 ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors ArithmeticQuantifierBlocks ArithmeticDomainSyntax.
From ManuscriptArithmeticPass Require Import DegreeProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rn := rename_term.
Definition sc B T n x := fact T (Succ B) Scope [n;x].
Definition old B T := model B T (Succ B).
Definition details B T n q x y := match q with
 | universe|index=>fact T (Succ B) Natural [x;y]
 | lambda|pi=>And (sc B T n x) (sc B T (Succ n) y)
 | app=>And (sc B T n x) (sc B T n y) end.
Lemma sc_ren B T n x f : rename_formula f (sc B T n x)=sc (rn f B)(rn f T)(rn f n)(rn f x).
Proof. unfold sc;rewrite fact_rename;reflexivity. Qed.
Lemma details_ren B T n q x y f : rename_formula f (details B T n q x y)=
 details (rn f B)(rn f T)(rn f n) q (rn f x)(rn f y).
Proof. destruct q;cbn [details rename_formula];rewrite ?sc_ren,?fact_rename;reflexivity. Qed.
Lemma form_ren q x y f : rn f (form q x y)=form q (rn f x) (rn f y).
Proof. destruct q;first [apply ArithmeticBinaryConstructors.binary_rename|apply ArithmeticArgumentPruning.unary_rename]. Qed.
Lemma open_scope G B T n s Z (M:derives G(old B T)) (P:derives G(sc B T n s))
 (use:forall J f, mv G J f -> forall q x y,
    derives J(Eq (form q x y) (rn f s)) ->
    derives J(details (rn f B)(rn f T)(rn f n) q x y) -> derives J(rename_formula f Z)) : derives G Z.
Proof.
 eapply ArithmeticHornCases.checker; [|exact M|exact (and_left _ _ _ P)|exact (and_right _ _ _ P)].
 assert (leafcase:forall v,ArithmeticHornCases.branch (ArithmeticScopeConstructors.leaf_clause v)
       G B T (Succ B) (invoke Scope [n;s]) Z).
 { intro v;unfold ArithmeticHornCases.branch;set (c:=ArithmeticScopeConstructors.leaf_clause v).
   pose (H:=here (ArithmeticBoundedQuantifierBlocks.context (ArithmeticClauseFormula.local_count c) B G)
     (ArithmeticGroundHornSyntax.matrix c T (Succ B) (invoke Scope [n;s]))).
   pose (input:=ArithmeticClauseArguments.argument _ c T (Succ B) Scope _ [n;s] 1
          (ArithmeticScopeClauseViews.leaf_head v) H).
   pose (natrow:=ArithmeticScopeClauseViews.leaf_natural _ v _ _ _ H).
   destruct v; [eapply (use _ _ (ArithmeticSourceModelWitnesses.under_block 3 G B _) index (Var 1) (Var 2))|
   eapply (use _ _ (ArithmeticSourceModelWitnesses.under_block 3 G B _) universe (Var 1) (Var 2))];
     first [exact input|exact natrow]. }
 assert (nodecase:forall q,ArithmeticHornCases.branch (ArithmeticScopeConstructors.node_clause q)
       G B T (Succ B) (invoke Scope [n;s]) Z).
 { intro q;unfold ArithmeticHornCases.branch;set (c:=ArithmeticScopeConstructors.node_clause q).
   pose (H:=here (ArithmeticBoundedQuantifierBlocks.context (ArithmeticClauseFormula.local_count c) B G)
     (ArithmeticGroundHornSyntax.matrix c T (Succ B) (invoke Scope [n;s]))).
   pose (input:=ArithmeticClauseArguments.argument _ c T (Succ B) Scope _ [n;s] 1
          (ArithmeticScopeClauseViews.node_head q) H).
   pose (depth:=ArithmeticClauseArguments.argument _ c T (Succ B) Scope _ [n;s] 0
          (ArithmeticScopeClauseViews.node_head q) H).
   pose (left:=ArithmeticScopeClauseViews.first_scope _ q _ _ _ H).
   pose (right:=ArithmeticScopeClauseViews.second_scope _ q _ _ _ H).
   destruct q; [eapply (use _ _ (ArithmeticSourceModelWitnesses.under_block 3 G B _) pi (Var 1) (Var 2))|
     eapply (use _ _ (ArithmeticSourceModelWitnesses.under_block 3 G B _) lambda (Var 1) (Var 2))|
     eapply (use _ _ (ArithmeticSourceModelWitnesses.under_block 3 G B _) app (Var 1) (Var 2))];
    try exact input.
   all: apply and_intro.
   all: eapply two_equal;[first [exact depth|apply successor;exact depth]|apply eq_reflexivity|first [exact left|exact right]].
 }
 split;[apply (leafcase false)|split;[apply (leafcase true)|split;[apply (nodecase ArithmeticBinaryConstructors.PiNode)|
 split;[apply (nodecase ArithmeticBinaryConstructors.LamNode)|split;[apply (nodecase ArithmeticBinaryConstructors.AppNode)|exact tt]]]]].
Qed.
