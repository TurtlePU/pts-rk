(** Install the abstraction after the bounded body IH. The saved field has
    the raised operand key; the parent trace has the incoming key. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFormulaActions ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticPairDeductions
 ArithmeticPairSquaring ArithmeticTypedVariable ArithmeticFactTransport.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptProbeTelescope Require TypingInduction WeakRows.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptOperandWeakening Require Result Install Conversion.
From ManuscriptPassDeletedRules Require LambdaTyping LambdaWires BinderInstall.
From ManuscriptPassCertificateCost Require Rewrite Pricing Nested Double.
From ManuscriptCertificateShells Require Constructors.
From ManuscriptDeletionWalk Require Import Invariant Services Rules Child.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=TypingProgram.extend.
Local Abbreviation Q:=Double.ceiling.
(** The physical child is in both extended source telescopes. *)
Definition child_fields(a:RoundLogic.env):=[Succ(a 0);ext(a 1)(a 5);ext(a 2)(a 9);a 8;a 6;a 7;a 10].
Definition body_row a:=TypingInduction.regs(child_fields a).
(** t = substituted annotation, body, family, original and new body labels,
    lifted operand subject, marks, classifier, and certificate. *)
Definition state(a w t:RoundLogic.env)i:=nth i [Zero;Succ(w 1);Succ(w 2);ext(w 3)(t 0);ext(w 4)(a 9);
 t 5;t 6;t 7;w 8;t 8;t 3;t 1;t 4;t 2;Zero;Zero]Zero.
Definition shapes(a w t:RoundLogic.env):=And(Eq(w 11)(lam(t 0)(t 1)))
 (And(Eq(w 12)(lam(SubjectTags.grades(a 3)(a 4))(t 4)))(Eq(w 13)(prod(a 3)(a 4)(t 0)(t 2)))).
Definition ranks(p a:RoundLogic.env):=And(LookupBanks.rows(bank p)10 Natural[a 3;a 9])
 (And(LookupBanks.rows(bank p)10 Natural[a 4;a 10])(LookupBanks.rows(bank p)10 Maximum[Succ(a 9);a 10;a 11])).
Local Ltac section_of a:=first[exact a|exact(and_left _ _ _ a)|let r:=constr:(and_right _ _ _ a)in section_of r].
Local Ltac collect:=repeat match goal with |-Install.fit _ _ (_::_)=>apply Conversion.cons_fit | |-Install.fit _ _ []=>exact(Conversion.nil_fit _ _)end.
Local Definition left G tag x y b (bound:derives G(Le(binary tag x y)b)):derives G(Le x b):=
 transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _(ArithmeticBinaryConstructors.first_bound G tag x y))bound.
Local Definition right G tag x y b(bound:derives G(Le(binary tag x y)b)):derives G(Le y b):=
 transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _(ArithmeticBinaryConstructors.second_bound G tag x y))bound.
Local Definition unary_field G tag x b(bound:derives G(Le(unary tag x)b)):derives G(Le x b):=
 transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _(ArithmeticPairDeductions.right_bound G(atom tag)x))bound.
Definition destination(a w t:RoundLogic.env)q i:=nth i[w 1;w 3;w 4;a 3;a 4;t 0;t 1;t 2;q;a 9;a 10;a 11]Zero.
Theorem post G p a w t q
 (env:derives G(fixed p))(parent:derives G(inputs p(coords intro_lam a)w))(view:derives G(shapes a w t))
 (rank:derives G(ranks p a))(fits:forall i,i<16->derives G(Le(w i)(p 25)))
 (lift:derives G(Le(t 8)(ArithmeticPairSquaring.square(w 9))))
 (child:derives G(Invariant.rows p(body_row a)(state a w t)q)):derives G(answer p(coords intro_lam a)w).
Proof.
 pose(x:=coords intro_lam a);pose(local:=and_left _ _ _ parent);pose(fund:=and_right _ _ _ parent).
 pose(size:=and_left _ _ _ local).
 pose(sx:=and_left _ _ _ view);pose(sh:=and_left _ _ _(and_right _ _ _ view));pose(st:=and_right _ _ _(and_right _ _ _ view)).
 pose(sz:=left_equality _ _ _ _ sx(and_left _ _ _(and_right _ _ _ size))).
 pose(hz:=left_equality _ _ _ _ sh(and_left _ _ _(and_right _ _ _(and_right _ _ _ size)))).
 pose(tz:=left_equality _ _ _ _ st(and_right _ _ _(and_right _ _ _(and_right _ _ _ size)))).
 pose(X:=left _ _ _ _ _ sz);pose(bd:=right _ _ _ _ _ sz);pose(Y:=right _ _ _ _ _ tz);pose(h:=right _ _ _ _ _ hz).
 pose(tags:=left _ _ _ _ _ hz);pose(ca:=unary_field _ _ _ _ (left _ _ _ _ _ tags));pose(cb:=unary_field _ _ _ _ (right _ _ _ _ _ tags)).
 pose(dst:=destination a w t q);pose(C:=Pricing.written SubjectTags.lambda_case dst).
 pose(tab:=receiver _ p 3 _ eq_refl env).
 pose(trace:=Constructors.typing G(p 21)(p 23)(p 24)(p 20)(w 9)(w 14)(w 15)SubjectTags.lambda_case a dst(fun _=>t 8)
  tab(receiver _ p 6 _ eq_refl env)ltac:(section_of fund)ltac:(section_of fund)ltac:(section_of fund)ltac:(section_of fund)
  (tt,(ca,(cb,(X,(bd,(Y,((lift,and_right _ _ _ child),tt)))))))).
 pose(cost:=Nested.accepted _ _ _ _ _ _ _ _ _ tab trace ltac:(section_of fund) ltac:(section_of fund) ltac:(section_of fund)).
 pose(out:=transitive _ _ _ _(transitive _ _ _ _ cost ltac:(section_of fund))(receiver _ p 8 _ eq_refl env)).
 pose(qa:=transitive _ _ _ _(Pricing.by_slot G SubjectTags.lambda_case dst 8 5 eq_refl)out).
 pose(base:=and_left _ _ _ fund).
 pose(limit:=and_right _ _ _(and_right _ _ _(and_right _ _ _ fund))).
 pose(B:=transitive _ _ _ _ (transitive _ _ _ _ base(Double.mono _ _ _(Double.operand G(w 14)(w 15))))
  (transitive _ _ _ _ limit(receiver _ p 8 _ eq_refl env))).
 pose(incl:=fun z(b:derives G(Le z(p 20)))=>transitive _ _ _ _ b B).
 pose(wfit:=fun i(b:i<16)=>transitive _ _ _ _ (fits i b)(receiver _ p 9 _ eq_refl env)).
 pose(na:=and_left _ _ _ rank);pose(nb:=and_left _ _ _(and_right _ _ _ rank));pose(mx:=and_right _ _ _(and_right _ _ _ rank)).
 pose(i0:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 na)(receiver _ p 7 _ eq_refl env)).
 pose(j0:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 nb)(receiver _ p 7 _ eq_refl env)).
 pose(g0:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 2 mx)(receiver _ p 7 _ eq_refl env)).
 pose(pair:=and_left _ _ _ child).
 apply(put G p x w C);apply and_intro;[|exact trace].
 eapply(BinderInstall.change_wires _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sx sh st);apply and_intro.
 - apply(Install.typing _ _ _ _ _(p 22)intro_lam dst(receiver _ p 0 _ eq_refl env)(receiver _ p 4 _ eq_refl env)).
   + apply Install.at_field;collect;first[exact qa|exact i0|exact j0|exact g0|apply incl;assumption|apply wfit;lia].
   + change(Install.fit G(p 22)[w 1;w 3;w 4;C;lam(t 0)(t 1);prod(a 3)(a 4)(t 0)(t 2);a 11]);collect;
     first[exact out|exact g0|apply incl;assumption|apply wfit;lia].
   + cbn;auto 8.
   + apply and_intro;[exact(and_left _ _ _ pair)|apply eq_reflexivity].
   + exact(and_intro _ _ _ na(and_intro _ _ _ nb(and_intro _ _ _ mx(eq_reflexivity _ _)))).
 - pose(l:=fun i=>nth i[a 3;a 4;t 0;t 1;t 2;q;t 4]Zero).
   apply(Install.label _ _ _(p 22)SubjectTags.lambda_case l(receiver _ p 1 _ eq_refl env)(receiver _ p 5 _ eq_refl env)).
   + apply Install.at_field;collect;first[exact qa|apply incl;assumption].
   + change(Install.fit G(p 22)[C;lam(SubjectTags.grades(a 3)(a 4))(t 4)]);collect;first[exact out|exact(incl _ hz)].
   + apply and_intro;[exact(and_right _ _ _ pair)|apply eq_reflexivity].
Qed.
Lemma ranks_ren p a f:rename_formula f(ranks p a)=ranks(mapped(rn f)p)(mapped(rn f)a).
Proof. unfold ranks,LookupBanks.rows;cbn[rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma shapes_ren a w t f:rename_formula f(shapes a w t)=shapes(mapped(rn f)a)(mapped(rn f)w)(mapped(rn f)t).
Proof. unfold shapes;cbn[rename_formula];rewrite !LambdaWires.lam_ren,LambdaWires.grades_ren;
 unfold prod,ap,sort;rewrite !ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma state_ren a w t f i:rn f(state a w t i)=state(mapped(rn f)a)(mapped(rn f)w)(mapped(rn f)t)i.
Proof. unfold state;destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]]];
 cbn[nth rename_term];unfold ext;rewrite ?ArithmeticBinaryConstructors.binary_rename;try reflexivity;destruct i;reflexivity. Qed.
Lemma head_ren k a f i(hk:In k types):rn f(coords k a i)=coords k(mapped(rn f)a)i.
Proof. unfold coords;rewrite WeakRows.reg_ren,WeakRows.head_ren by exact hk;reflexivity. Qed.
Lemma fixed_ren p f:rename_formula f(fixed p)=fixed(mapped(rn f)p).
Proof. change(rename_formula f(fixed(mapped(subst_term p)Var))=fixed(mapped(rn f)p)).
 rewrite <-(fixed_sub Var p),ArithmeticFormulaActions.rename_subst_formula,fixed_sub;reflexivity.
Qed.
Theorem from_body G p a w t
 (env:derives G(fixed p))(parent:derives G(inputs p(coords intro_lam a)w))(view:derives G(shapes a w t))
 (rank:derives G(ranks p a))(fits:forall i,i<16->derives G(Le(w i)(p 25)))
 (lift:derives G(Le(t 8)(ArithmeticPairSquaring.square(w 9))))
 (IH:derives G(goal p(body_row a)))(body_request:derives G(request p(body_row a)(state a w t)))
 (visible:forall i,i<14->i<>9->derives G(Le(state a w t i)(p 25))):derives G(answer p(coords intro_lam a)w).
Proof.
 pose(call:=Child.field G p(coords intro_lam a)w(body_row a)(state a w t)CAbstraction
 [a 3;a 4;a 5;a 6;a 7;a 8]5 env(and_right _ _ _ parent)eq_refl eq_refl lift IH body_request (eq_reflexivity _ _)visible).
 eapply(Child.open_answer _ _ _ _ _ call);intros J f m q child;rewrite answer_ren.
 pose(pp:=mapped(rn f)p);pose(aa:=mapped(rn f)a);pose(ww:=mapped(rn f)w);pose(tt:=mapped(rn f)t).
 pose proof(m _ env)as services;rewrite fixed_ren in services.
 pose proof(m _ view)as shape;rewrite shapes_ren in shape. pose proof(m _ rank)as grades;rewrite ranks_ren in grades.
 pose proof(m _ parent)as incoming;unfold inputs in incoming;cbn[rename_formula]in incoming;rewrite request_ren,credit_ren in incoming.
 assert(par:derives J(inputs pp(coords intro_lam aa)ww)).
 { unfold inputs,request,sizes,credit,frame,cut,mapped in incoming|-*;repeat rewrite head_ren in incoming by(cbn;auto 8);exact incoming. }
 assert(found:derives J(Invariant.rows pp(body_row aa)(state aa ww tt)q)).
 { unfold Invariant.rows,mapped in child;repeat rewrite state_ren in child;exact child. }
 pose(out:=post J pp aa ww tt q services par shape grades(fun i hi=>m _ (fits i hi))(m _ lift)found).
 unfold answer,Invariant.rows,mapped;repeat rewrite head_ren by(cbn;auto 8);exact out.
Qed.
Print Assumptions from_body.
