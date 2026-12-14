(** Read the Shift of the physical tagged product. Only its codomain
    increments the cutoff. Both stored numerical sort tags are invariant. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticCallArguments ArithmeticFactTransport ArithmeticShiftNodeView ArithmeticOperationLeaves ArithmeticBinaryConstructors
 ArithmeticArgumentPruning ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptErasureShift Require Import Resources Clause.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptOperandWeakening Require Result.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term.
Lemma sort_ren c f:rn f(sort c)=sort(rn f c).
Proof. apply ArithmeticArgumentPruning.unary_rename. Qed.
Lemma marks_ren ca cb f:rn f(SubjectTags.grades ca cb)=SubjectTags.grades(rn f ca)(rn f cb).
Proof. unfold SubjectTags.grades;rewrite binary_rename,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma prod_ren ca cb A B f:rn f(prod ca cb A B)=prod(rn f ca)(rn f cb)(rn f A)(rn f B).
Proof. unfold prod,ap,sort;rewrite !binary_rename,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma split G q W R k x y out Z (M:derives G(model W R(Succ W)))(sg:derives G(graph W R k(binary(tag q)x y)out))
 (use:forall J f,moves G J f->forall x' y',derives J(Eq(rn f out)(binary(tag q)x' y'))->
 derives J(graph(rn f W)(rn f R)(rn f k)(rn f x)x')->derives J(graph(rn f W)(rn f R)(next q(rn f k))(rn f y)y')->derives J(rename_formula f Z)):
 derives G Z.
Proof. pose(v:=ArithmeticShiftNodeView.node_view _ q _ _ _ _ _ _ M sg).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact v];unfold ArithmeticQuantifierBlocks.raise.
 apply(use _ _ (ArithmeticSourceModelWitnesses.under_block 2 G W _)(Var 1)(Var 0));first[
 exact(and_left _ _ _(here _ _))|exact(and_left _ _ _(and_right _ _ _(here _ _)))|exact(and_right _ _ _(and_right _ _ _(here _ _)))]. Qed.
Lemma tags G W R k ca cb v(m:derives G(model W R(Succ W)))(sg:derives G(graph W R k(SubjectTags.grades ca cb)v)):
 derives G(Eq v(SubjectTags.grades ca cb)).
Proof.
 eapply(split G AppNode W R k(sort ca)(sort cb)v _ m sg);intros J f mv x y eq l r.
 pose proof(mv _ m)as mm;rewrite model_rename in mm;rewrite sort_ren in l,r;cbn[rename_formula];rewrite marks_ren.
 eapply transitivity;[exact eq|apply binary_equal]. all:eapply ArithmeticOperationLeaves.shift_sort_value;first[exact mm|exact l|exact r].
Qed.
Definition header ca cb A:=ap(SubjectTags.grades ca cb)A.
Lemma head_ren ca cb A f:rn f(header ca cb A)=header(rn f ca)(rn f cb)(rn f A).
Proof. unfold header,ap;rewrite binary_rename,marks_ren;reflexivity. Qed.
Lemma annotation G W R k ca cb A y Z (M:derives G(model W R(Succ W)))(sg:derives G(graph W R k(header ca cb A)y))
 (use:forall J f,moves G J f->forall A',derives J(Eq(rn f y)(header(rn f ca)(rn f cb)A'))->
 derives J(graph(rn f W)(rn f R)(rn f k)(rn f A)A')->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(split G AppNode W R k(SubjectTags.grades ca cb)A y _ M sg);intros J f mv x A' eq l r.
 pose proof(mv _ M)as mm;rewrite model_rename in mm;rewrite marks_ren in l.
 apply(use _ _ mv A');[|exact r]. eapply transitivity;[exact eq|apply binary_equal;[exact(tags _ _ _ _ _ _ _ mm l)|apply eq_reflexivity]].
Qed.
Lemma product G W R k ca cb A B t Z (M:derives G(model W R(Succ W)))(sg:derives G(graph W R k(prod ca cb A B)t))
 (use:forall J f,moves G J f->forall A' B',derives J(Eq(rn f t)(prod(rn f ca)(rn f cb)A' B'))->
 derives J(graph(rn f W)(rn f R)(rn f k)(rn f A)A')->derives J(graph(rn f W)(rn f R)(Succ(rn f k))(rn f B)B')->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(split G PiNode W R k(header ca cb A)B t _ M sg);intros J f mv x B' eq l r.
 pose proof(mv _ M)as mm;rewrite model_rename in mm;rewrite head_ren in l.
 eapply(annotation J _ _ _ _ _ _ _ _ mm l);intros K g mg A' eh da.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;pose(ij:=fun i=>g(f i));apply(use _ ij(ArithmeticSourceStageSelection.compose _ _ _ _ _ mv mg)A'(rn g B')).
 - pose proof(mg _ eq)as e;cbn[rename_formula]in e;rewrite binary_rename,rename_term_comp in e.
   eapply transitivity;[exact e|apply binary_equal;[|apply eq_reflexivity]]. unfold header,ap in eh;rewrite !rename_term_comp in eh;exact eh.
 - rewrite !rename_term_comp in da;exact da.
 - pose proof(mg _ r)as dr;rewrite graph_ren in dr;cbn[next rename_term]in dr;rewrite !rename_term_comp in dr;exact dr.
Qed.
Lemma retarget G V H T K n D E c s h A g u v B
 (es:derives G(Eq s u))(eh:derives G(Eq h v))(eA:derives G(Eq A B))
 (r:derives G(Result.proof_at V H T K n D E c s h A g)):
 derives G(Result.proof_at V H T K n D E c u v B g).
Proof.
 eapply(Result.open_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ r);intros J f mv q b pair;rewrite Result.proof_ren.
 apply(Result.put _ _ _ _ _ _ _ _ _ _ _ _ _ q b);apply and_intro.
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [rn f n;rn f D;rn f E;q;rn f s;rn f A;rn f g]);[|exact(and_left _ _ _ pair)].
   repeat split;first[exact(mv _ es)|exact(mv _ eA)|apply eq_reflexivity|exact tt].
 - eapply two_equal;[apply eq_reflexivity|exact(mv _ eh)|exact(and_right _ _ _ pair)].
Qed.
Print Assumptions product.
