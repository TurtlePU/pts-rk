(** Open both physical tagger rows.  The two inversions may introduce different
    local registers, so carry the first row's literal premise keys through the second. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticCallArguments ArithmeticArgumentPruning ArithmeticBinaryConstructors.
From ManuscriptFormationGraph Require TaggedReplay CutPlan CutClause.
From ManuscriptArithmeticDecoration Require SubjectTags TagInductionRules.
From ManuscriptSourceSix Require TaggerView.
From ManuscriptShiftNodes Require Node Physical.
From ManuscriptShiftInduction Require Emit.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts SubjectTags.
Local Abbreviation rn:=rename_term.
Lemma full_ren op a l f:rn f(Node.full op a l)=Node.full op(act f a)(act f l).
Proof. destruct op;unfold Node.full,grades;cbn [TaggedReplay.full];repeat rewrite ArithmeticBinaryConstructors.binary_rename;
 try unfold SubjectTags.grades;repeat rewrite ArithmeticBinaryConstructors.binary_rename;repeat rewrite ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma row_move G J f V H ps i l j (m:mv G J f)(row:Physical.row_at G V H ps i l j):
 Physical.row_at J(rn f V)(rn f H)(map(rn f)ps)i(act f l)j.
Proof. pose proof(m _ row)as h;unfold Physical.row_at,SubjectTags.row in *;rewrite fact_rename in h;
 change(derives J(fact(rn f H)(Succ(rn f V))Tree[rn f(CutPlan.at_slot ps i);rn f(l j);rn f(l(S j))]))in h;
 rewrite CutPlan.slot_ren in h;exact h. Qed.
Lemma children_move G J f V H op ps l(m:mv G J f)(r:Physical.children G V H op ps l):
 Physical.children J(rn f V)(rn f H)op(map(rn f)ps)(act f l).
Proof. destruct op;cbn[Physical.children]in *;try exact tt;try split;eapply row_move;first[exact m|exact(fst r)|exact(snd r)|exact r]. Qed.
Lemma twice G V H U F op a b ps qs x h y n Z (pc:length ps=kids op)(qc:length qs=kids op)
 (old:derives G(SubjectTags.model V H))(new:derives G(SubjectTags.model U F))
 (left:derives G(SubjectTags.row V H(Node.key op a ps)x h))(right:derives G(SubjectTags.row U F(Node.key op b qs)y n))
 (use:forall J f,mv G J f->forall l r,
 Physical.children J(rn f V)(rn f H)op(map(rn f)ps)l->
 Physical.children J(rn f U)(rn f F)op(map(rn f)qs)r->
 derives J(Eq(Node.full op(act f a)l)(rn f x))->derives J(Eq(Node.full op(act f b)r)(rn f y))->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Physical.open_tag _ _ _ _ _ _ _ _ _ pc old left);intros J f mf l first dx _.
 pose proof(mf _ right)as rr;unfold SubjectTags.row in rr;rewrite fact_rename in rr.
 change(derives J(SubjectTags.row(rn f U)(rn f F)(rn f(Node.key op b qs))(rn f y)(rn f n)))in rr;
 unfold Node.key in rr;rewrite Emit.digit_ren in rr.
 pose proof(mf _ new)as model';rewrite TaggerView.model_ren in model'.
 eapply(Physical.open_tag J _ _ op(act f b)(map(rn f)qs) _ _ _ ltac:(now rewrite length_map)model' rr).
 intros I g mg r second dy _;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 set(j:=fun i=>g(f i)). pose proof(children_move _ _ _ _ _ _ _ _ mg first)as ff.
 pose proof(mg _ dx)as xx;cbn [rename_formula]in xx;rewrite full_ren in xx.
 assert(aa:forall z v,Node.full op(act g(act f z))v=Node.full op(act j z)v).
 { intros z v;destruct op;unfold Node.full,act;cbn [TaggedReplay.full];repeat rewrite ArithmeticEquality.rename_term_comp;reflexivity. }
 assert(mm:forall xs,map(rn g)(map(rn f)xs)=map(rn j)xs).
 { intro xs;rewrite map_map;apply map_ext;intro z;exact(ArithmeticEquality.rename_term_comp z g f). }
 rewrite aa,ArithmeticEquality.rename_term_comp in xx,dy;rewrite mm in ff,second;
 repeat rewrite ArithmeticEquality.rename_term_comp in ff,second.
 refine(use I j _ (act g l)r ff second xx dy).
 Unshelve. intros A q;unfold j;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(mg _ (mf _ q)).
Qed.
Print Assumptions twice.
