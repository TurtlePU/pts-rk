(** Dispatch two actual tagged typings of the same written subject.
    Conversion may occur on either side. Equal head symbols force the
    two remaining original principal rules to coincide. *)
From Stdlib Require Import List Arith.PeanoNat.
From ManuscriptComparisonNodes Require SelectedNode TaggedNode ClauseView.
From ManuscriptSourceSix Require TaggerView.
From ManuscriptArithmeticDecoration Require SubjectTags TagInductionRules TagInductionChildren.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules
 ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticTreeDeductions ArithmeticDomainSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Lemma parameter_ren k a f:map(rn f)(TaggedNode.parameters k a)=TaggedNode.parameters k(act f a).
Proof. destruct k;reflexivity. Qed.
Lemma data_ren k a f:rn f(SubjectTags.data k a)=SubjectTags.data k(act f a).
Proof. destruct k;unfold SubjectTags.data,SubjectTags.grades;repeat rewrite ArithmeticBinaryConstructors.binary_rename;
 repeat rewrite ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma marks_ren k a f:rn f(SubjectTags.marks k a)=SubjectTags.marks k(act f a).
Proof. destruct k;unfold SubjectTags.marks,SubjectTags.grades;repeat rewrite ArithmeticBinaryConstructors.binary_rename;
 repeat rewrite ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma move G J f W R V H p d C s T x l k a b (m:mv G J f)
 (v:SelectedNode.view G W R V H p d C s T x l k a b):
 SelectedNode.view J(rn f W)(rn f R)(rn f V)(rn f H)(rn f p)(rn f d)(rn f C)(rn f s)(rn f T)(rn f x)(rn f l)k(act f a)(act f b).
Proof.
 destruct v as [bound node literal full labels head tests guards params kids tags];constructor.
 - intros i hi;exact(m _ (bound i hi)).
 - pose proof(m _ node)as E;cbn[rename_formula]in E;rewrite TagInductionRules.node_ren in E;exact E.
 - pose proof(m _ literal)as E;cbn[rename_formula]in E;rewrite TaggedNode.node_ren,ArithmeticTypedSourceApplicationRules.codes_rename in E.
   unfold TaggedNode.proofs in E|-*;rewrite map_map in E;exact E.
 - pose proof(m _ full)as E;cbn[rename_formula]in E;rewrite data_ren in E;exact E.
 - pose proof(m _ labels)as E;cbn[rename_formula]in E;rewrite marks_ren in E;exact E.
 - pose proof(m _ head)as E;cbn[rename_formula]in E;unfold ClauseView.judgment_of in E;
   rewrite ArithmeticDigitSubstitution.rename_subst_term,ArithmeticTypedSourceTreeViews.tj_rename in E;exact E.
 - pose proof(m _ tests)as E;unfold ClauseView.tests in E;rewrite ArithmeticFormulaActions.rename_subst_formula in E;exact E.
 - pose proof(m _ guards)as E;rewrite TaggedNode.guards_ren in E;exact E.
 - intros i hi;pose proof(m _ (params i hi))as E;cbn[rename_formula]in E;
   rewrite <-parameter_ren,TagInductionChildren.mapped_nth;exact E.
 - intros i hi;pose proof(m _ (kids i hi))as E;rewrite fact_rename in E;cbn[map]in E;
   rewrite <-TaggedNode.subgoals_ren,TagInductionChildren.mapped_nth;exact E.
 - exact(TaggerView.children_move _ _ _ _ _ _ _ m tags).
Qed.
Definition allowed k j := k=SubjectTags.conversion_case \/ j=SubjectTags.conversion_case \/ k=j.
Lemma compatible G k j a b Z (same:derives G(Eq(SelectedNode.subject k a)(SelectedNode.subject j b)))
 (use:allowed k j -> derives G Z):derives G Z.
Proof.
 destruct k,j;first[solve[apply use;unfold allowed;auto]|
 apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact same];discriminate].
Qed.
Theorem inspect G W R V H p q d C s T U x l y b Z (old:derives G(model W R(Succ W)))
 (tags:derives G(SubjectTags.model V H))
 (lhs:derives G(fact R(Succ W)Tree[p;tj d C s T]))(rhs:derives G(fact R(Succ W)Tree[q;tj d C s U]))
 (lp:derives G(SubjectTags.row V H p x l))(rp:derives G(SubjectTags.row V H q y b))
 (use:forall J f k j a t v w, mv G J f -> allowed k j ->
  SelectedNode.view J(rn f W)(rn f R)(rn f V)(rn f H)(rn f p)(rn f d)(rn f C)(rn f s)(rn f T)(rn f x)(rn f l)k a t ->
  SelectedNode.view J(rn f W)(rn f R)(rn f V)(rn f H)(rn f q)(rn f d)(rn f C)(rn f s)(rn f U)(rn f y)(rn f b)j v w ->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(SelectedNode.inspect _ _ _ _ _ _ _ _ _ _ _ _ _ old tags lhs lp).
 intros I f k a t m L. pose proof(m _ old)as raw;rewrite model_rename in raw.
 pose proof(m _ tags)as M;rewrite TaggerView.model_ren in M.
 pose proof(m _ rhs)as Q;rewrite fact_rename in Q;cbn[map]in Q;rewrite ArithmeticTypedSourceTreeViews.tj_rename in Q.
 pose proof(m _ rp)as tag;unfold SubjectTags.row in tag;rewrite fact_rename in tag.
 eapply(SelectedNode.inspect _ _ _ _ _ _ _ _ _ _ _ _ _ raw M Q tag).
 intros J g j v w u Rview.
 pose proof(move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u L)as Lview.
 repeat rewrite ArithmeticEquality.rename_term_comp in Lview.
 repeat rewrite ArithmeticEquality.rename_term_comp in Rview.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 set(h:=fun i=>g(f i)).
 assert(mv0:mv G J h)by(intros F v0;unfold h;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(u _ (m _ v0))).
 pose proof(SelectedNode.original_judgment _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lview)as HL.
 pose proof(SelectedNode.original_judgment _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rview)as HR.
 rewrite SelectedNode.judgment in HL,HR.
 destruct(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ HL)as [_ [_ [S1 _]]].
 destruct(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ HR)as [_ [_ [S2 _]]].
 apply(compatible J k j (act g a)v _ (ArithmeticEquality.transitivity _ _ _ _ S1(symmetry _ _ _ S2))).
 intro ok;exact(use J h k j (act g a)(act g t)v w mv0 ok Lview Rview).
Qed.
Print Assumptions inspect.
