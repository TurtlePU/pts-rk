(** Identify ordinary substitution results on the actual five-field Church
    body. The domain and abstract codomain slots use the original Shift rows. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticOrderDeductions
 ArithmeticCallArguments ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticShiftCancellation
 ArithmeticOperationLeaves ArithmeticSubstitutionVariableValues ArithmeticSubstitutionNodeView ArithmeticSubstitutionBinaryConstructors
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticExistingRawSubstitution ArithmeticRawSubstitutionModelSyntax
 ArithmeticScopeViews ArithmeticModelCarrier ArithmeticFactTransport.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From AgreementIntegration Require Import AgreementApplicationResult.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation sh:=shift_term.
Local Abbreviation tag:=ArithmeticBinaryConstructors.tag. Local Abbreviation next:=ArithmeticBinaryConstructors.next.
Local Abbreviation link:=ArithmeticSubstitutionBinaryConstructors.link.
Definition sub R W k u s t:=fact R(Succ W) Substitute[k;u;s;t].
Definition lift R W s t:=fact R(Succ W) Shift[Zero;s;t].
Lemma sub_ren R W k u s t f:rename_formula f(sub R W k u s t)=sub(rn f R)(rn f W)(rn f k)(rn f u)(rn f s)(rn f t).
Proof. unfold sub;rewrite fact_rename;reflexivity. Qed.
Lemma lift_ren R W s t f:rename_formula f(lift R W s t)=lift(rn f R)(rn f W)(rn f s)(rn f t).
Proof. unfold lift;rewrite fact_rename;reflexivity. Qed.
Definition determines G R W k u s t:=forall J f z,moves G J f->
 derives J(sub(rn f R)(rn f W)(rn f k)(rn f u)(rn f s)z)->derives J(Eq z(rn f t)).
Definition right_result G q R W k u s t:=forall J f v z,moves G J f->
 derives J(link q(rn f R)(Succ(rn f W))(rn f u)v)->
 derives J(sub(rn f R)(rn f W)(rn f(next q k))v(rn f s)z)->derives J(Eq z(rn f t)).
Lemma node G q R W k u a b c d (M:derives G(model W R(Succ W)))(left:determines G R W k u a c)
 (right:right_result G q R W k u b d):determines G R W k u(binary(tag q)a b)(binary(tag q)c d).
Proof.
 intros J f z mv S;unfold sub in S;rewrite ArithmeticBinaryConstructors.binary_rename in S.
 pose proof(mv _ M)as m;rewrite model_rename in m.
 pose proof(ArithmeticSubstitutionNodeView.node_view J q _ _ _ _ _ _ _ m S) as view.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact view].
 unfold ArithmeticQuantifierBlocks.raise;cbn [rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename.
 set(g:=fun i=>3+i).
 match goal with |-derives (?H::?C) _=>pose(P:=here C H);
 assert(push:moves G(H::C)(fun i=>g(f i))) by
 (intros F h;apply under;rewrite <-(@ArithmeticDomainSyntax.rename_formula_comp F g f);apply ArithmeticBoundedQuantifierBlocks.push,mv,h)
 end.
 pose(root:=and_left _ _ _ P);pose(rest:=and_right _ _ _ P).
 pose(lnk:=and_left _ _ _ rest);pose(both:=and_right _ _ _ rest).
 pose(l:=and_left _ _ _ both);pose(r:=and_right _ _ _ both).
 eapply transitivity;[exact root|]. rewrite ArithmeticBinaryConstructors.binary_rename. apply ArithmeticBinaryConstructors.binary_equal.
 all: repeat rewrite rename_term_comp.
 - apply(left _ (fun i=>g(f i)) _ push).
   unfold sub;unfold ArithmeticClauseFormula.up in l;rewrite !rename_term_comp in l;unfold ArithmeticClauseFormula.up;rewrite !rename_term_comp;exact l.
 - apply(right _ (fun i=>g(f i)) (Var 0) _ push).
   + unfold ArithmeticClauseFormula.up in lnk;rewrite !rename_term_comp in lnk;unfold ArithmeticClauseFormula.up;rewrite !rename_term_comp;exact lnk.
   + unfold sub;unfold ArithmeticClauseFormula.up in r;rewrite !rename_term_comp in r;
     unfold ArithmeticClauseFormula.up;rewrite !rename_term_comp,ArithmeticBinaryConstructors.next_rename;exact r.
Qed.
Definition app_map G R W k u a b c d (M:derives G(model W R(Succ W)))
 (L:determines G R W k u a c)(D:determines G R W k u b d):determines G R W k u(ap a b)(ap c d).
Proof. eapply(node G ArithmeticBinaryConstructors.AppNode);[exact M|exact L|].
 intros J f v z mv same HF;apply(D J f z mv).
 eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply symmetry;exact same|apply eq_reflexivity|apply eq_reflexivity|exact HF].
Qed.
Definition sort_map G R W k u a (M:derives G(model W R(Succ W))):determines G R W k u(sort a)(sort a).
Proof. intros J f z mv P;pose proof(mv _ M)as m;rewrite model_rename in m.
 unfold sort;rewrite ArithmeticArgumentPruning.unary_rename. eapply ArithmeticOperationLeaves.substitution_sort_value;[exact m|].
 unfold sub,sort in P;rewrite ArithmeticArgumentPruning.unary_rename in P;exact P. Qed.
Definition shifted_map G R W k u a b (M:derives G(model W R(Succ W)))(h:derives G(fact R(Succ W) Shift[k;a;b])):
 determines G R W k u b a.
Proof. intros J f z mv P;pose proof(mv _ M)as m;pose proof(mv _ h)as s;rewrite model_rename in m;rewrite fact_rename in s.
 exact(ArithmeticShiftCancellation.cancel _ _ _ _ _ _ _ _ m s P). Qed.
Definition selected_map G R W k u i (M:derives G(model W R(Succ W)))(val:derives G(fact R(Succ W)Natural[i;k])):
 determines G R W k u(var i)u.
Proof. intros J f z mv P;pose proof(mv _ M)as m;pose proof(mv _ val)as v;rewrite model_rename in m;rewrite fact_rename in v.
 unfold sub,var in P;rewrite ArithmeticArgumentPruning.unary_rename in P.
 exact(ArithmeticSubstitutionVariableValues.selected_value _ _ _ _ _ _ _ m v P). Qed.
Definition spine head t0 t1 t2 t3 t4:=ap(ap(ap(ap(ap head t0)t1)t2)t3)t4.
Definition pi_body a b xs ys:=spine(var(nc 0))(sort(nc 0))(sort a)(sort b)xs ys.
Theorem open_body G R W a b xs ys x y k (M:derives G(model W R(Succ W)))
 (zero:derives G(fact R(Succ W)Natural[nc 0;Zero]))(X:derives G(lift R W x xs))(Y:derives G(lift R W y ys)):
 determines G R W Zero k(pi_body a b xs ys)(spine k(sort(nc 0))(sort a)(sort b)x y).
Proof. unfold pi_body,spine. repeat first[apply app_map;[exact M| |]|apply sort_map,M|apply selected_map;assumption|eapply shifted_map;[exact M|eassumption]]. Qed.
Definition install G B S W R n u t v (small:derives G(model B S(Succ B)))(large:derives G(model W R(Succ W)))
 (space:derives G(Le(ArithmeticRawSubstitutionModelSyntax.target B)W))(arg:derives G(scope S B n u))
 (body:derives G(scope S B(Succ n)t))(value:determines G R W Zero u t v):derives G(sub R W Zero u t v).
Proof.
 eapply ex_elim;[exact(ArithmeticExistingRawSubstitution.construct G B S W R n Zero u t small large space arg body(ArithmeticOrderDeductions.zero _ _))|].
 unfold shift_formula;rewrite sub_ren.
 match goal with |-derives (?h::?J) _=>pose(P:=and_right _ _ _ (here J h));
 assert(mv:moves G(h::J) Datatypes.S)by(intros A D;apply under,renaming,D) end.
 eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply(value _ _ _ mv P)|exact P].
Qed.
Print Assumptions open_body.
