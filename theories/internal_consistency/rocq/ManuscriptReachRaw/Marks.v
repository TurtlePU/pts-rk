(** Scope constructors for the literal marked wire of the six instructions.
    Lambda labels use both numeric grades from the same typing instruction. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticScopeConstructors ArithmeticScopeCarrier ArithmeticModelCarrier
 ArithmeticBinaryConstructors ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticStructuralCallBounds.
From ManuscriptArithmeticElaboration Require PassScopes.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingViews TypingProgram.
From ManuscriptPassLabels Require Import CertificateLabels LabelViews.
From ManuscriptOperandWalk Require Formation.
From ManuscriptOperandWeakening Require VariableMarks.
From ManuscriptReachRaw Require Import MarkLogic.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(RoundLogic.mapped(rn f)).
Local Abbreviation num p a i:=(fact(p 7)(Succ(p 6))Natural[a;i]).
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Definition ready G p := derives G(setup p).
Definition raw G p (M:ready G p):derives G(ArithmeticCheckerFacts.ArithmeticCheckerFacts.model(p 6)(p 7)(Succ(p 6))).
Proof. part M. Defined.
Definition labels G p (M:ready G p):derives G(CertificateLabels.model(p 4)(p 5)).
Proof. part M. Defined.
Lemma pay G p c n h t (M:ready G p)(N:derives G(Le n(p 8)))(C:derives G(row(p 4)(p 5)c h))
 (E:derives G(Eq h t)):derives G(Le(invoke Scope[n;t])(p 6)).
Proof. eapply ArithmeticScopeCarrier.head_bound;[part M|exact N|]. eapply left_equality;[exact E|].
 eapply transitive;[exact(Workspace.field _ _ _ _ _ 1 C)|part M]. Qed.
Lemma number G p a i (M:ready G p)(N:derives G(fact(p 2)(Succ(p 3))Natural[a;i])):
 derives G(num p a i).
Proof. eapply ArithmeticModelCarrier.original_fact;[part M|part M|exact(raw _ _ M)|exact N]. Qed.
Lemma frozen G pi p a n h(M:ready G p)(N:derives G(Le n(p 8)))
 (C:derives G(row(p 4)(p 5)(Formation.certificate pi a)h)):derives G(scoped(p 6)(p 7)n h).
Proof.
 pose(E:=Formation.inert _ pi _ _ _ _ (labels _ _ M)C).
 eapply two_equal;[apply eq_reflexivity|exact(symmetry _ _ _ E)|].
 eapply(ArithmeticScopeConstructors.leaf G false _ _ _ _ Zero(raw _ _ M)).
 - eapply(PassScopes.zero_row G(p 8));[exact(raw _ _ M)|part M].
 - apply eq_reflexivity.
 - exact(pay G _ _ _ _ _ M N C E).
Qed.
Lemma variable G p i n h(M:ready G p)(C:derives G(row(p 4)(p 5)(node CVar[i])h))
 (S:derives G(scoped(p 6)(p 7)n(var i))):derives G(scoped(p 6)(p 7)n h).
Proof. eapply two_equal;[apply eq_reflexivity|exact(symmetry _ _ _(VariableMarks.at_leaf _ _ _ _ _ (labels _ _ M)C))|exact S]. Qed.

Local Ltac move_ready m M:=let H:=fresh "models" in pose proof(m _ M)as H;rewrite setup_ren in H.
Local Ltac move_row m C:=let H:=fresh "label" in pose proof(m _ C)as H;unfold row in H;rewrite fact_rename in H.
Lemma abstraction G p n a b A s B c h i j (M:ready G p)(N:derives G(Le n(p 8)))
 (C:derives G(row(p 4)(p 5)(node CAbstraction[a;b;A;s;B;c])h))
 (na:derives G(num p a i))(nb:derives G(num p b j))(rec:derives G(action p(Succ n)c)):
 derives G(scoped(p 6)(p 7)n h).
Proof.
 eapply(LabelViews.lambda _ _ _ _ _ _ _ _ _ _ _ (labels _ _ M)C);intros J f m t child E.
 unfold scoped;rewrite fact_rename;move_ready m M;move_row m C.
 pose proof(m _ rec)as I;rewrite action_ren in I;pose(body:=get _ _ _ _ _ I child).
 pose(dst:=raw _ _ models).
 pose(paid:=pay J(act f p)_ _ _ _ models(m _ N)label(symmetry _ _ _ E)).
 eapply two_equal;[apply eq_reflexivity|exact E|].
 refine(ArithmeticScopeConstructors.node J LamNode _ _ _ _ _ dst _ body paid).
 eapply PassScopes.grade_scope;[exact dst| | |exact(PassScopes.left_room _ _ LamNode _ _ _ paid)].
 - pose proof(m _ na)as X;rewrite fact_rename in X;exact X.
 - pose proof(m _ nb)as X;rewrite fact_rename in X;exact X.
Qed.
Lemma application G p n (a:env) h (M:ready G p)(N:derives G(Le n(p 8)))
 (C:derives G(row(p 4)(p 5)(node CApplication[a 3;a 4;a 5;a 6;a 7;a 8;a 9;a 10])h))
 (fn:derives G(action p n(a 9)))(arg:derives G(action p n(a 10))):derives G(scoped(p 6)(p 7)n h).
Proof.
 eapply(LabelViews.inspect _ _ _ _ _ _ (labels _ _ M)C);intros k J f v m cc E kids.
 destruct k;rewrite LabelViews.code_ren in cc;
 try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact cc];discriminate].
 pose(codes:=ArithmeticTreeDeductions.unary_injective _ CApplication _ _ cc).
 pose(l:=two_equal _ _ _ _ _ _ _ _ (LabelViews.component _ _ _ 6 codes eq_refl)(eq_reflexivity _ _)(kids 0 _ _ eq_refl)).
 pose(r:=two_equal _ _ _ _ _ _ _ _ (LabelViews.component _ _ _ 7 codes eq_refl)(eq_reflexivity _ _)(kids 1 _ _ eq_refl)).
 pose proof(m _ fn)as I;pose proof(m _ arg)as J0;rewrite action_ren in I,J0.
 move_ready m M;move_row m C;unfold scoped;rewrite fact_rename.
 pose(paid:=pay J(act f p)_ _ _ _ models(m _ N)label(symmetry _ _ _ E)).
 eapply two_equal;[apply eq_reflexivity|exact E|].
 exact(ArithmeticScopeConstructors.node J AppNode _ _ _ _ _ (raw _ _ models)(get _ _ _ _ _ I l)(get _ _ _ _ _ J0 r)paid).
Qed.
