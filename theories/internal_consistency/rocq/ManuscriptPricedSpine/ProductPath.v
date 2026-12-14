(** One signed comparison between the whole products.  If a conversion
    was traversed, the combined proof still fits the processed operator's
    physical key. Otherwise the constructed key is literal reflexivity. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticEquality ArithmeticSourceModelWitnesses ArithmeticTypedVariable
 ArithmeticArgumentPruning ArithmeticNumeralDeductions ArithmeticPairDeductions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace GradeDispatch.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews TypingProgram.
From ManuscriptHitCommon Require Edge.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptArithmeticDecoration Require Storage.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation Q:=Double.ceiling.
Definition source key y p:=Or(Le p key)(Eq p(unary ERefl y)).
Definition contents U H n key A T x y p:=And(Edge.rows U H n A T x y p)(source key y p).
Definition matrix(a:env):=contents(a 3)(a 4)(a 5)(a 6)(a 7)(a 8)(a 0)(a 1)(a 2).
Definition path U H n key A T:=locals 3 U(matrix Var)[U;H;n;key;A;T](fun _=>Zero).
Lemma matrix_sub a s:subst_formula s(matrix a)=matrix(mapped(subst_term s)a).
Proof. unfold matrix,contents,source,Edge.rows,Edge.code,Edge.tree;cbn [subst_formula];
 rewrite !fact_subst,ArithmeticTypedVariable.unary_subst;reflexivity. Qed.
Lemma path_ren U H n key A T f:rename_formula f(path U H n key A T)=
 path(rn f U)(rn f H)(rn f n)(rn f key)(rn f A)(rn f T).
Proof. unfold path;rewrite locals_ren;reflexivity. Qed.
Lemma put G U H n key A T x y p
 (left:derives G(Edge.code U H n A x))(right:derives G(Edge.code U H n T y))
 (edge:derives G(Edge.tree U H n p x y))(proof_size:derives G(source key y p)):
 derives G(path U H n key A T).
Proof.
 apply(introduce G 3 U(matrix Var)[U;H;n;key;A;T](fun _=>Zero)(fields[x;y;p](fun _=>Zero))).
 - intros [|[|[|j]]] fit;try lia;first[exact(Workspace.field _ _ _ _ _ 2 left)|
   exact(Workspace.field _ _ _ _ _ 2 right)|exact(Workspace.field _ _ _ _ _ 1 edge)].
 - unfold RoundLogic.call;rewrite (matrix_sub Var);exact(and_intro _ _ _ (and_intro _ _ _ left(and_intro _ _ _ right edge))proof_size).
Qed.
Theorem read G U H n key A T Z(h:derives G(path U H n key A T))
 (use:forall J f,moves G J f->forall x y p,
 derives J(Edge.code(rn f U)(rn f H)(rn f n)(rn f A)x)->
 derives J(Edge.code(rn f U)(rn f H)(rn f n)(rn f T)y)->
 derives J(Edge.tree(rn f U)(rn f H)(rn f n)p x y)->
 derives J(source(rn f key)y p)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(eliminate _ _ _ _ _ _ _ h);intros J f m v bounds data.
 unfold RoundLogic.call in data;rewrite (matrix_sub Var) in data;pose(rows:=and_left _ _ _ data).
 exact(use J f m(v 0)(v 1)(v 2)(and_left _ _ _ rows)(and_left _ _ _(and_right _ _ _ rows))
 (and_right _ _ _(and_right _ _ _ rows))(and_right _ _ _ data)).
Qed.
Lemma erasure_floor G U R m H n t y (six:derives G(TypingProgram.model U R m H))(right:derives G(Edge.code U H n t y)):
 derives G(Le(atom ERefl)y).
Proof.
 eapply(inspect_code _ _ _ _ _ _ _ _ _ six right);intros J f k a mv N T Y site.
 eapply right_equality;[exact Y|]. eapply transitive;[|destruct k;apply ArithmeticPairDeductions.tag_bound].
 exact(ArithmeticNumeralDeductions.order 32 16 ltac:(lia) J).
Qed.
Theorem price G U R m H n t y p key h(six:derives G(TypingProgram.model U R m H))
 (right:derives G(Edge.code U H n t y))(shape:derives G(source key y p))
 (operator:derives G(Le key(Q h)))(caller:derives G(Le y(Q h))):
 derives G(Le p(Q(Storage.steps 7 h))).
Proof.
 eapply(GradeDispatch.either _ _ _ _ shape);intros J lift eq.
 - eapply transitive;[exact eq|eapply transitive;[exact(lift _ operator)|apply Double.bump]].
 - eapply left_equality;[apply ArithmeticEquality.symmetry;exact eq|].
   apply Double.join;[eapply transitive;[exact(lift _ (erasure_floor _ _ _ _ _ _ _ _ six right))|]|];exact(lift _ caller).
Qed.
Print Assumptions read.
Print Assumptions price.
