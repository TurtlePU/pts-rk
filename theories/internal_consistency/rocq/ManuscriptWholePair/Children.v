(** Descent from the actual physical proof. The two tagger premisses of a
    lambda use original slots zero and two; the middle formation is also
    available as an original child. *)
From Stdlib Require Import List Lia.
From ManuscriptComparisonNodes Require SelectedNode ClauseView TaggedNode.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptArithmeticDecoration Require SubjectTags RuleStorage.
From ManuscriptSourceSix Require TaggerView.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticPairDeductions ArithmeticCallBounds.
Import ListNotations ArithmeticTreeCodes.ArithmeticTreeCodes StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation position:=PhysicalOccurrence.occurs.
Definition visible G W root c:=(derives G(position W root c)*derives G(Le c W))%type.
Lemma right G W root x y (old:visible G W root(pair_term x y)):visible G W root y.
Proof.
 split;[exact(and_right _ _ _(PhysicalOccurrence.children G W root x y(fst old)(snd old)))|].
 exact(transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _(ArithmeticPairDeductions.right_bound G x y))(snd old)).
Qed.
Lemma member G W root xs i (lim:i<length xs)(old:visible G W root(codes xs)):
 derives G(position W root(nth i xs Zero)).
Proof.
 revert i lim old;induction xs as [|x xs ih];intros [|i] lim old;cbn in lim;try lia.
 - exact(and_left _ _ _(PhysicalOccurrence.children G W root x(codes xs)(fst old)(snd old))).
 - apply(ih i ltac:(lia)(right _ _ _ _ _ old)).
Qed.
Lemma at_slot G W root c k b i (lim:i<SubjectTags.kids k)
 (code:derives G(Eq(SubjectTags.node k b)c))(old:visible G W root c):
 derives G(And(position W root(SelectedNode.subtree k b i))(Le(Succ(SelectedNode.subtree k b i))c)).
Proof.
 pose(use:=eq_subst G c (SubjectTags.node k b)
  (And(position(shift_term W)(shift_term root)(Var 0))(Le(Var 0)(shift_term W)))(symmetry _ _ _ code)).
 unfold inst in use;cbn[subst_formula]in use;rewrite !PhysicalOccurrence.occurs_sub,!instantiate_shift_term in use.
 pose(now:=use(and_intro _ _ _(fst old)(snd old))).
 pose(nodes:=right _ _ _ _ _(right _ _ _ _ _(and_left _ _ _ now,and_right _ _ _ now))).
 apply and_intro.
 - unfold SelectedNode.subtree. rewrite <-(RuleStorage.slot b _ (S(SubjectTags.fields k)) i lim).
   exact(member _ _ _ _ _ ltac:(rewrite map_length,seq_length;exact lim) nodes).
 - exact(right_equality _ _ _ _ code(TaggerView.below _ _ _ _ lim)).
Qed.

Local Arguments SelectedNode.children {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.tag_rows {G W R V H p d C s T x l k a b}.
Inductive port : SubjectTags.source_rule -> nat -> nat -> nat -> nat -> Type :=
 | product_domain : port SubjectTags.product_case 0 0 9 10
 | product_family : port SubjectTags.product_case 1 1 11 12
 | lambda_domain : port SubjectTags.lambda_case 0 0 11 12
 | lambda_body : port SubjectTags.lambda_case 2 1 13 14
 | application_function : port SubjectTags.application_case 0 0 9 10
 | application_operand : port SubjectTags.application_case 1 1 11 12
 | conversion_subject : port SubjectTags.conversion_case 0 0 9 10.
Lemma inspect G W R V H c d C s T x l k a b i j u v
 (edge:port k i j u v)(site:SelectedNode.view G W R V H c d C s T x l k a b):
 derives G(And(fact R(Succ W)Tree[SelectedNode.subtree k b i;nth i(ClauseView.subjudgments k a)Zero])
              (SubjectTags.row V H(SelectedNode.subtree k b i)(b u)(b v))).
Proof.
 apply and_intro.
 - apply(SelectedNode.children site);destruct edge;cbn;lia.
 - destruct edge; first[exact(SelectedNode.tag_rows site 0 _ eq_refl)|exact(SelectedNode.tag_rows site 1 _ eq_refl)].
Qed.
Print Assumptions at_slot.
Print Assumptions inspect.
