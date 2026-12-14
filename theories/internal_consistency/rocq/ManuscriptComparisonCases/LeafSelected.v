(** Literal variable and sort clauses in the common original context. *)
From Stdlib Require Import List Lia.
From ManuscriptComparisonCases Require CaseContext FixedTables.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptSourceStageTyping Require LeafPairs.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptHeightEquality Require Resources.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticCallCongruence.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Arguments CaseContext.fields {G e tags p d C s T x l k a b}.
Local Arguments CaseContext.models {G e tags h k z parent}.
Local Arguments CaseContext.payment {G e tags h k z parent}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.full {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.params {G W R V H p d C s T x l k a b}.
Definition kind (var:bool):=if var then SubjectTags.variable_case else SubjectTags.sort_case.
Lemma data G e tags p d C s T x l var a t (v:CaseContext.site G e tags p d C s T x l(kind var)a t):
 derives G(Eq(SelectedNode.subject(kind var)a)x).
Proof.
 eapply ArithmeticEquality.transitivity;[|exact(SelectedNode.full v)].
 destruct var;apply ArithmeticCallCongruence.pair_equal;try apply eq_reflexivity;
 exact(symmetry _ _ _ (SelectedNode.params v 2 ltac:(cbn;lia))).
Qed.
Theorem compare G e tags h k z parent p q d C s T U x l y b n var a t a' t'
 (win:CaseContext.window G e tags h k z parent)
 (L:CaseContext.site G e tags p d C s T x l(kind var)a t)(R:CaseContext.site G e tags q d C s U y b(kind var)a' t'):
 CaseContext.output G e parent n T U x y.
Proof.
 destruct(FixedTables.at_slot _ _ _ _ _ _ _ win)as [sites [W [R0 S]]].
 destruct(CaseContext.fields L)as [_ [lc [ls lt]]]. destruct(CaseContext.fields R)as [_ [rc [rs rt]]].
 pose(common:=ArithmeticEquality.transitivity _ _ _ _ ls(symmetry _ _ _ rs)).
 eapply(CaseContext.retarget _ _ _ _ _ _ _ _ _ _ _ _ _ _ (FixedTables.storage _ _ _(CaseContext.payment win))
  (eq_reflexivity _ _)lt rt(data _ _ _ _ _ _ _ _ _ _ _ _ _ L)(data _ _ _ _ _ _ _ _ _ _ _ _ _ R)).
 destruct var.
 - exact(LeafPairs.variables G e z n(and_left _ _ _ sites)W R0 S(e 0)(e 1)a a'
  (Resources.original _ _ (CaseContext.models win))(ArithmeticEquality.transitivity _ _ _ _ lc(symmetry _ _ _ rc))
  common(SelectedNode.premises L)(SelectedNode.premises R)).
 - exact(LeafPairs.sorts G e z n(and_left _ _ _ sites)W R0 S(a 4)(a' 4)common).
Qed.
Print Assumptions compare.
