(** The joint original and tagger view for one occurrence. All rows and
    equations are deductions in the caller's current EA context. *)
From Stdlib Require Import List.
From ManuscriptComparisonNodes Require ClauseView NodeView TaggedNode.
From ManuscriptArithmeticDecoration Require SubjectTags TagInductionRules.
From ManuscriptSourceSix Require TaggerView.
From ManuscriptSourceTyping Require FormationSites.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticClauseFormula ArithmeticFormulaActions
 ArithmeticTypedSourceTreeViews ArithmeticDigitSubstitution ArithmeticTypedSourceApplicationRules ArithmeticTreeDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn := rename_term.
Definition subject k (a:nat->term):=match k with
 |SubjectTags.sort_case=>unary TSort(a 4) |SubjectTags.variable_case=>unary TVar(a 4)
 |SubjectTags.product_case=>binary TPi(a 4)(a 5) |SubjectTags.lambda_case=>binary TLam(a 4)(a 6)
 |SubjectTags.application_case=>binary TApp(a 6)(a 7) |SubjectTags.conversion_case=>a 4 end.
Definition classifier k (a:nat->term):=match k with
 |SubjectTags.sort_case=>unary TSort(nc 0) |SubjectTags.variable_case|SubjectTags.conversion_case=>a 6
 |SubjectTags.product_case=>unary TSort(a 11) |SubjectTags.lambda_case=>binary TPi(a 4)(a 5)
 |SubjectTags.application_case=>a 8 end.
Lemma judgment k a:ClauseView.judgment_of k a=tj(a 0)(a 1)(subject k a)(classifier k a).
Proof. destruct k;reflexivity. Qed.
Definition subtree k (b:nat->term)i:=b(S(SubjectTags.fields k)+i).
Record view G W R V H p d C s T x l k a b := make {
 bounded_vars:forall i,i<ArithmeticClauseFormula.local_count(ClauseView.clause k) -> derives G(Le(a i)W);
 root:derives G(Eq(SubjectTags.node k b)p);
 raw_root:derives G(Eq(NodeView.node k a(codes(TaggedNode.proofs k b)))p);
 full:derives G(Eq(SubjectTags.data k b)x);
 labels:derives G(Eq(SubjectTags.marks k b)l);
 original_judgment:derives G(Eq(ClauseView.judgment_of k a)(tj d C s T));
 original_tests:derives G(ClauseView.tests k a);
 premises:derives G(FormationSites.premises W R(ClauseView.clause k)a);
 params:forall i,i<SubjectTags.fields k->derives G(Eq(b(1+i))(nth i(TaggedNode.parameters k a)Zero));
 children:forall i,i<SubjectTags.kids k->derives G(fact R(Succ W)Tree[subtree k b i;nth i(ClauseView.subjudgments k a)Zero]);
 tag_rows:TaggerView.child_rows G V H k b
}.
Theorem inspect G W R V H p d C s T x l Z (raw:derives G(model W R(Succ W)))
 (tags:derives G(SubjectTags.model V H))(tree:derives G(fact R(Succ W)Tree[p;tj d C s T]))
 (row:derives G(SubjectTags.row V H p x l))
 (use:forall J f k a b,mv G J f ->
 view J(rn f W)(rn f R)(rn f V)(rn f H)(rn f p)(rn f d)(rn f C)(rn f s)(rn f T)(rn f x)(rn f l)k a b ->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(NodeView.from_tree _ _ _ _ _ _ _ _ _ raw tree);intros k I f a cs m bound shape eq kids tests prem.
 pose proof(m _ raw)as original;rewrite model_rename in original.
 pose proof(m _ tags)as tagger;rewrite TaggerView.model_ren in tagger.
 pose proof(m _ row)as tagrow;unfold SubjectTags.row in tagrow;rewrite fact_rename in tagrow.
 eapply(TaggedNode.at_clause I _ _ _ _ k a _ cs _ _ _ original tagger shape kids tagrow).
 intros J g b u node literal dx dl pars sub tagged.
 set(v:=fun i=>g(f i)). assert(push:mv G J v)by(intros A proof;unfold v;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(u _ (m _ proof))).
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use J v k(act g a)b push).
 repeat rewrite ArithmeticEquality.rename_term_comp in node. repeat rewrite ArithmeticEquality.rename_term_comp in literal. repeat rewrite ArithmeticEquality.rename_term_comp in dx.
 repeat rewrite ArithmeticEquality.rename_term_comp in dl. repeat rewrite ArithmeticEquality.rename_term_comp in sub.
 repeat rewrite ArithmeticEquality.rename_term_comp in tagged.
 constructor;try assumption.
 - intros i hi;pose proof(u _ (bound i hi))as B;cbn[rename_formula]in B;rewrite ArithmeticEquality.rename_term_comp in B;exact B.
 - pose proof(u _ eq)as E;cbn[rename_formula]in E;unfold ClauseView.judgment_of in E;
   rewrite ArithmeticDigitSubstitution.rename_subst_term,ArithmeticTypedSourceTreeViews.tj_rename in E.
   repeat rewrite ArithmeticEquality.rename_term_comp in E;exact E.
 - pose proof(u _ tests)as test;unfold ClauseView.tests in test;rewrite ArithmeticFormulaActions.rename_subst_formula in test;exact test.
 - pose proof(u _ prem)as P;rewrite TaggedNode.guards_ren in P;repeat rewrite ArithmeticEquality.rename_term_comp in P;exact P.
Qed.
Print Assumptions inspect.
