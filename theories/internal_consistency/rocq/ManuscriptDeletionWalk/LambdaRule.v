(** The local obligation at a retained binder concerns input data only:
    recover a compact copy of the active operand and the declaration in
    the lookup banks. Both the IH and the output certificate stay private
    to the deduction below. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSymbolicVectorClock ArithmeticBinaryConstructors ArithmeticFormulaActions.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptPassTelescope Require SurvivorStep.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptProbeTelescope Require TypingInduction WeakRows.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptOperandWeakening Require Install.
From ManuscriptOperandWalk Require Endpoint.
From ManuscriptDeletionWalk Require Import Invariant Rules Services Abstraction Binder AbstractionView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=TypingProgram.extend. Local Abbreviation act f:=(mapped(rn f)).
Definition classified(t:RoundLogic.env) A i:=match i with 7=>A|_=>t i end.
Record entry G p a w t (d:RoundLogic.env):Type:=Entry {
 declaration:SurvivorStep.site G(bank p)(w 1)(w 2)(a 1)(w 3)(w 5)(t 5)(a 5)(t 0);
 erased:derives G(fact(p 15)(Succ(p 14))Code[w 1;t 0;d 5]); erase_size:derives G(Le(d 5)(p 22));
 type_shift:derives G(LookupBanks.rows(bank p)8 Shift[Zero;w 7;d 6]);
 label_shift:derives G(LookupBanks.rows(bank p)8 Shift[Zero;w 6;t 6]);
 donor:derives G(TypingProgram.model(d 0)(p 11)(Succ(p 10))(d 1)); donor_labels:derives G(CertificateLabels.model(d 2)(d 3));
 copy:derives G(CertificateLabels.paired(d 2)(d 3)(d 0)(d 1)(w 1)(w 3)(w 4)(w 9)(w 5)(w 6)(w 7)(w 8));
 source_room:derives G(Le(d 0)(d 4)); raw_bound:derives G(Le(p 10)(d 4)); fits:derives G(Le(d 4)(p 25));
 raw_room:derives G(Le(Endpoint.width(d 4))(p 12)); six_room:derives G(Le(Endpoint.width(d 4))(p 14));
 label_room:derives G(Le(Endpoint.width(d 4))(p 16));
 addresses:Install.fit G(d 4)[t 0;a 9;ext(w 3)(t 0);ext(w 4)(a 9)]
}.
Definition packet G p a w:Type:=
 (derives G(fixed p)*derives G(inputs p(coords intro_lam a)w)*derives G(ranks p a)*
 derives G(TypingInduction.judgment p(body_row a))*(forall i,i<16->derives G(Le(w i)(p 25))))%type.
Lemma move G J p a w f (m:moves G J f)(data:packet G p a w):packet J(act f p)(act f a)(act f w).
Proof.
 destruct data as [[[[E R] rank] body] fits0];repeat split.
 - pose proof(m _ E)as z;rewrite fixed_ren in z;exact z.
 - pose proof(m _ R)as z;unfold inputs in z;cbn[rename_formula]in z;rewrite request_ren,credit_ren in z.
   unfold inputs,request,sizes,credit,frame,cut,mapped in z|-*;repeat rewrite head_ren in z by(cbn;auto 8);exact z.
 - pose proof(m _ rank)as z;rewrite ranks_ren in z;exact z.
 - pose proof(m _ body)as z;unfold TypingInduction.judgment in z;rewrite fact_rename in z.
   change(derives J(fact(rn f(p 1))(Succ(rn f(p 0)))ArithmeticCheckerProgram.Rule(map(rn f)(child_fields a))))in z.
   unfold child_fields in z;cbn[map rename_term]in z;unfold ext in z;rewrite !ArithmeticBinaryConstructors.binary_rename in z;exact z.
 - intros;apply(m _ (fits0 _ H)).
Qed.
Definition access C:=forall G p a w t Z,derives G(subst_formula p C)->packet G p a w->derives G(shapes a w t)->derives G(wires p a w t)->
 derives G(shifts p a w t)->
 (forall J f,moves G J f->forall d,entry J(act f p)(act f a)(act f w)(act f t)d->derives J(rename_formula f Z))->derives G Z.
Lemma ih_move G J p a f(m:moves G J f)(I:derives G(goal p(body_row a))):derives J(goal(act f p)(body_row(act f a))).
Proof.
 pose proof(m _ I)as z;unfold goal in z;rewrite ArithmeticFusedSymbolicVectorClock.value_ren in z.
 eapply(eq_rect _ (derives J)z _);apply ArithmeticFusedSymbolicVectorClock.value_ext;[reflexivity|].
 intros [|[|[|[|[|[|[|i]]]]]]] hi;try lia;unfold body_row,child_fields,TypingInduction.regs;cbn[nth rename_term];
 unfold ext;rewrite ?ArithmeticBinaryConstructors.binary_rename;reflexivity.
Qed.
Lemma after_read C (supply:access C) G p a w t (ambient:derives G(subst_formula p C))(data:packet G p a w)(I:derives G(goal p(body_row a)))
 (shape:derives G(shapes a w t))(wire:derives G(wires p a w t))(physical:derives G(shifts p a w t)):
 derives G(answer p(coords intro_lam a)w).
Proof.
 eapply(supply _ _ _ _ _ _ ambient data shape wire physical);intros J f m d ent.
 destruct(move _ _ _ _ _ _ m data)as [[[[E R] rk] body] bounds].
 destruct ent as [site er eb ts ms model lm operand S W z rr sr lr vis].
 pose proof(m _ shape)as sh;rewrite shapes_ren in sh;pose proof(m _ wire)as wr;rewrite wires_ren in wr.
 pose(t':=classified(act f t)(d 6)).
 pose(out:=Binder.write J(act f p)(act f a)(act f w)t'(d 0)(d 1)(d 2)(d 3)(d 4)(d 5) E R sh rk wr
  (ih_move _ _ _ _ _ m I)bounds site er eb ts ms model lm operand S W z rr sr lr vis).
 rewrite answer_ren;unfold answer,Invariant.rows,mapped;repeat rewrite head_ren by(cbn;auto 8);exact out.
Qed.
Theorem deduct C (supply:access C):branch(And(fixed Var)C)intro_lam.
Proof.
 intros G p a w service M head locals children original IH fit req.
 change(derives G(And(subst_formula p(fixed Var))(subst_formula p C)))in service.
 pose proof(and_left _ _ _ service)as env;rewrite fixed_sub in env.
 pose(ambient:=and_right _ _ _ service:derives G(subst_formula p C)).
 pose(b:=raw_banks _ p env);pose(inc:=transitive _ _ _ _(sz _ _ b)(zw _ _ b)).
 pose(cp:=LookupBanks.copy _ _ b 0 10 ltac:(simpl;auto)ltac:(simpl;tauto)inc).
 pose(rr:=and_intro _ _ _ (cp _ _(original 0 _ _ eq_refl))(and_intro _ _ _ (cp _ _(original 1 _ _ eq_refl))(cp _ _(original 2 _ _ eq_refl)))).
 assert(data:packet G p a w)by exact(env,req,rr,children 0 _ _ eq_refl,fit).
 pose(ih:=IH 0 _ eq_refl).
 eapply(AbstractionView.inspect G p a w _ env(and_left _ _ _ req));intros J f m t sh wire phys;rewrite answer_ren.
 pose proof(m _ ambient)as funding;rewrite ArithmeticFormulaActions.rename_subst_formula in funding.
 pose(out:=after_read C supply J(act f p)(act f a)(act f w)t funding(move _ _ _ _ _ _ m data)(ih_move _ _ _ _ _ m ih)sh wire phys).
 unfold answer,Invariant.rows,mapped;repeat rewrite head_ren by(cbn;auto 8);exact out.
Qed.
Print Assumptions deduct.
