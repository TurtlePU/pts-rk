(** Views shared by the two original operations on the subject and label wires. *)
From Stdlib Require Import List Lia.
From ManuscriptDegreeDescent Require Import DegreeCaps.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticPass Require GradeDispatch Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticShiftNodeView ArithmeticSubstitutionNodeView
 ArithmeticOperationLeaves ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticSourceModelWitnesses
 ArithmeticSubstitutionBinaryConstructors ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticQuantifierBlocks ArithmeticShiftVariableShape ArithmeticShiftFunctionality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term.
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Definition action (sub:bool) W R j u s x:=if sub then fact R(Succ W)Substitute[j;u;s;x]
 else fact R(Succ W)Shift[j;s;x].
Definition lift (sub:bool) q W R u v:=if sub then ArithmeticSubstitutionBinaryConstructors.link q R(Succ W)u v else Eq u v.
Lemma action_ren sub W R j u s x f:rename_formula f(action sub W R j u s x)=
 action sub(rn f W)(rn f R)(rn f j)(rn f u)(rn f s)(rn f x).
Proof. destruct sub;apply fact_rename. Qed.
Lemma lift_ren sub q W R u v f:rename_formula f(lift sub q W R u v)=lift sub q(rn f W)(rn f R)(rn f u)(rn f v).
Proof. destruct sub,q;first[apply fact_rename|reflexivity]. Qed.
Lemma sort_value G sub W R j u a x (M:derives G(model W R(Succ W)))(P:derives G(action sub W R j u(unary TSort a)x)):
 derives G(Eq x(unary TSort a)).
Proof. destruct sub;[eapply ArithmeticOperationLeaves.substitution_sort_value|eapply ArithmeticOperationLeaves.shift_sort_value];eassumption. Qed.
Lemma fork G sub q W R j u a b s Z (M:derives G(model W R(Succ W)))
 (P:derives G(action sub W R j u(binary(tag q)a b)s))
 (use:forall J f,move G J f->forall x y v,
 derives J(Eq(rn f s)(binary(tag q)x y))->derives J(lift sub q(rn f W)(rn f R)(rn f u)v)->
 derives J(action sub(rn f W)(rn f R)(rn f j)(rn f u)(rn f a)x)->
 derives J(action sub(rn f W)(rn f R)(next q(rn f j))v(rn f b)y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 destruct sub.
 - pose proof(ArithmeticSubstitutionNodeView.node_view _ q _ _ _ _ _ _ _ M P)as view;
   eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact view];unfold ArithmeticQuantifierBlocks.raise.
   eapply(use _ _ (ArithmeticSourceModelWitnesses.under_block 3 G W _) (Var 2)(Var 1)(Var 0));
   [exact(and_left _ _ _(here _ _))|exact(and_left _ _ _(and_right _ _ _(here _ _)))|exact(and_left _ _ _(and_right _ _ _(and_right _ _ _(here _ _))))|exact(and_right _ _ _(and_right _ _ _(and_right _ _ _(here _ _))))].
 - pose proof(ArithmeticShiftNodeView.node_view _ q _ _ _ _ _ _ M P)as view.
   eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact view];unfold ArithmeticQuantifierBlocks.raise.
   eapply(use _ _ (ArithmeticSourceModelWitnesses.under_block 2 G W _) (Var 1)(Var 0)(rn(fun t=>2+t)u));
   [exact(and_left _ _ _(here _ _))|apply eq_reflexivity|exact(and_left _ _ _(and_right _ _ _(here _ _)))|exact(and_right _ _ _(and_right _ _ _(here _ _)))].
Qed.
Lemma tags G sub W R j u a b x (M:derives G(model W R(Succ W)))(P:derives G(action sub W R j u(SubjectTags.grades a b)x)):
 derives G(Eq x(SubjectTags.grades a b)).
Proof.
 eapply(fork G sub AppNode _ _ _ _ _ _ _ _ M P);intros J f m l r v eq linked left right.
 pose proof(m _ M)as md;rewrite model_rename in md.
 rewrite ArithmeticArgumentPruning.unary_rename in left,right.
 cbn [rename_formula];rewrite GradeDispatch.tag_ren;eapply transitivity;[exact eq|apply binary_equal].
 - exact(sort_value _ _ _ _ _ _ _ _ md left).
 - exact(sort_value _ _ _ _ _ _ _ _ md right).
Qed.
Lemma source G sub W R j u s s' x (E:derives G(Eq s s'))(P:derives G(action sub W R j u s x)):
 derives G(action sub W R j u s' x).
Proof. destruct sub;[eapply(ArithmeticFactTransport.transport _ _ _ _ [j;u;s;x])|eapply(ArithmeticFactTransport.transport _ _ _ _ [j;s;x])];
 [|exact P| |exact P];repeat split;first[apply eq_reflexivity|exact E|exact tt]. Qed.
Lemma output_bound G sub W R j u s x (P:derives G(action sub W R j u s x)):derives G(Le x W).
Proof. destruct sub;[exact(Workspace.field _ _ _ _ _ 3 P)|exact(Workspace.field _ _ _ _ _ 2 P)]. Qed.
