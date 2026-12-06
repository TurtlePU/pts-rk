(** Remove every trailing conversion in a bounded induction on its written
    certificate. Only a reached non-conversion rule is delegated to a
    principal case. Its hidden intermediate classifier is shifted here. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticCallArguments ArithmeticFormulaActions.
From ManuscriptErasureShift Require Import Resources Clause.
From ManuscriptSignedShift Require ScopedShift.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptOperandWeakening Require Import SpineFrame.
From ManuscriptOperandWeakening Require Conversion Result.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Definition query(e:env)(c T:term):=[e 16;e 17;e 18;c;e 21;T;e 25].
Definition args G e op a c T:=forall j,derives G(Eq(nth j(snd(head_row op a))Zero)(nth j(query e c T)Zero)).
Definition base_cases S:=forall G e op a c T U,In op [ax_sort;ax_var;ax_pi;intro_lam;elim_app]->
 derives G(subst_formula e S)->args G e op a c T->TypingViews.premises G(e 1)(Succ(e 6))(recursive_rows op a)->
 TypingViews.premises G(e 3)(Succ(e 2))(original op a)->derives G(SpineFrame.source e c T)->
 derives G(edge e T U)->derives G(result e c U).
Definition gives_frame S:=forall G e,derives G(subst_formula e S)->frame G e.
Lemma conversion G S (ready:gives_frame S)e c A B p eq x y U(env0:derives G(subst_formula e S))
 (I:derives G(past(both 2 schema)e c))(small:derives G(Le(Succ p)c))
 (cost:derives G(Le(node CConversion[A;B;p;eq])(e 6)))(old:derives G(SpineFrame.source e p A))
 (left:derives G(erases(e 6)(e 1)(e 16)A x))(right:derives G(erases(e 6)(e 1)(e 16)B y))
 (signed:derives G(fact(e 1)(Succ(e 6))Tree[e 16;eq;x;y]))(dst:derives G(edge e B U)):
 derives G(result e(node CConversion[A;B;p;eq])U).
Proof.
 pose(ctx:=ready G e env0);pose(F:=support ctx).
 eapply(ScopedShift.shifted _ (bank e)(e 16)(e 26)A _ (base _ _ F)(cutoff ctx)(Resources.source _ _ _ _ _ F left)).
 intros J f m A' sa _;rewrite result_ren,LabelViews.code_ren.
 pose(w:=act f e);pose proof(m _ env0)as env1;rewrite ArithmeticFormulaActions.rename_subst_formula in env1;pose(cc:=ready J w env1).
 pose proof(m _ I)as ih;rewrite past_ren in ih;pose proof(m _ old)as child;unfold SpineFrame.source in child;rewrite Result.pair_ren in child.
 pose proof(m _ dst)as sb;unfold edge in sb;rewrite graph_ren in sb.
 pose proof(m _ left)as l;pose proof(m _ right)as r;rewrite erases_ren in l,r;pose proof(m _ signed)as sig;rewrite fact_rename in sig.
 pose proof(m _ cost)as price;cbn[rename_formula]in price;rewrite LabelViews.code_ren in price.
 pose(next:=SpineFrame.invoke J w _ _ _ _ ih(m _ small)child sa).
 exact(Conversion.step J(bank w)(w 14)(w 15)(w 16)(w 19)(w 20)(w 23)(w 24)(w 25)(w 26)(rn f A)(rn f B)A'(rn f U)(rn f p)(rn f eq)(rn f x)(rn f y)
 (support cc)(target_labels cc)(target_room cc)price(visible cc)(cutoff cc) sa sb l r sig next).
Qed.
Lemma advance S (ready:gives_frame S)(leaves:base_cases S) G e c b (E:derives G(subst_formula e S))(I:derives G(past(both 2 schema)e c)):
 derives G(instance 2 schema b e c Var).
Proof.
 rewrite at_fields;unfold matrix;do 2 apply imp_intro.
 match goal with |-derives (?sh::?old::?B) _=>pose(P:=under _ sh _ (here B old));pose(H:=here (old::B)sh);
 pose(M:=under _ sh _ (under _ old _ E));pose(I0:=under _ sh _ (under _ old _ I))end.
 pose(ctx:=ready _ e M).
 eapply(TypingViews.inspect _ _ _ _ _ types _ _ _ type_group type_family (source_six _ _ (base _ _ (support ctx)))(and_left _ _ _ P)).
 intros op member J f a mv F rec orig;pose(w:=act f e);rewrite result_ren.
 pose proof(mv _ M)as m1;rewrite ArithmeticFormulaActions.rename_subst_formula in m1;pose(cc:=ready J w m1).
 pose proof(mv _ P)as pp;unfold SpineFrame.source in pp;rewrite Result.pair_ren in pp.
 pose proof(mv _ H)as gg;unfold edge in gg;rewrite graph_ren in gg.
 assert(fields:args J w op a(rn f c)(rn f(Var 0))).
 { intro i;pose proof(F i)as h.
   change(derives J(Eq(nth i(snd(head_row op a))Zero)(rn f(nth i(query e c(Var 0))Zero))))in h.
   rewrite <-ArithmeticArgumentPruning.nth_rename in h;exact h. }
 destruct op;cbn in member;try solve[exfalso;intuition discriminate].
 1-5:match type of fields with args _ _ ?o _ _ _=>exact(leaves _ w o a _ _ _ ltac:(cbn;auto 8) m1 fields rec orig pp gg)end.
 pose(c0:=fields 3);pose(lab:=LabelViews.conversion _ _ _ _ _ _ _ _ (source_labels cc)
 (two_equal _ _ _ _ _ _ _ _ (symmetry _ _ _ c0)(eq_reflexivity _ _)(and_right _ _ _ pp))).
 pose proof(mv _ I0)as ih;rewrite past_ren in ih.
 eapply(rekey J w _ _ _ c0). eapply(conversion J S ready w (rn f c)(a 3)(a 4)(a 5)(a 6)(a 9)(a 10)(rn f(Var 1))m1 ih).
 - eapply right_equality;[exact c0|exact(child_code J CConversion[a 3;a 4;a 5;a 6]2 ltac:(cbn;lia))].
 - eapply right_equality with(t:=w 6);[apply eq_reflexivity|].
   eapply left_equality;[exact(symmetry _ _ _ c0)|exact(Workspace.field _ _ _ _ _ 3(and_left _ _ _ pp))].
 - apply and_intro;[|exact lab]. eapply(ArithmeticFactTransport.transport _ _ _ _ [a 0;a 1;a 2;a 5;a 7;a 3;a 8]);[|exact(rec 0 _ _ eq_refl)].
   repeat split;first[exact(fields 0)|exact(fields 1)|exact(fields 2)|exact(fields 4)|exact(fields 6)|apply eq_reflexivity|exact tt].
 - eapply ArithmeticCallArguments.three_equal;[exact(fields 0)|apply eq_reflexivity|apply eq_reflexivity|exact(rec 1 _ _ eq_refl)].
 - eapply ArithmeticCallArguments.three_equal;[exact(fields 0)|apply eq_reflexivity|apply eq_reflexivity|exact(rec 2 _ _ eq_refl)].
 - eapply ArithmeticCallArguments.four_equal;[exact(fields 0)|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact(rec 3 _ _ eq_refl)].
 - eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|apply symmetry;exact(fields 5)|apply eq_reflexivity|exact gg].
Qed.
Theorem transport S (ready:gives_frame S)(leaves:base_cases S) G e c T U (env0:derives G(subst_formula e S))
 (P:derives G(SpineFrame.source e c T))(H:derives G(edge e T U)):derives G(result e c U).
Proof.
 pose proof(BoundedWalk.all 2 schema S small(advance S ready leaves)G e env0)as all.
 pose proof(all_elim _ _ c all)as cell;rewrite prop_inst in cell.
 pose(v:=fun i=>nth i[T;U]Zero).
 pose proof(BoundedWalk.read _ 2 schema true e c v cell ltac:(intros [|[|j]] l;first[exact(ShiftFrame.field _ _ _ _ _ 1 H)|exact(ShiftFrame.field _ _ _ _ _ 2 H)|lia]))as go.
 rewrite at_fields in go;exact(imp_elim _ _ _(imp_elim _ _ _ go P)H).
Qed.
Print Assumptions transport.
