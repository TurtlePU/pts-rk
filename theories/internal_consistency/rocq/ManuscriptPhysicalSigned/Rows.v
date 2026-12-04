(** Recovery invariant, guarded by depth plus the physical proof key.
    The guard has an extra unit for the right child of a binder. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticTermTowerBounds ArithmeticCallSyntax ArithmeticClauseInvariant ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution.
From ManuscriptArithmeticTyping Require TypingProgram TypingRows.
From ManuscriptArithmeticEquations Require EquationProgram EquationRows.
From ManuscriptPassCertificateCost Require Growth.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptObservationCost Require Import RowInduction.
From ManuscriptSignedSubstitution Require Import Fold Window.
From ManuscriptPhysicalSigned Require Export Envelope.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition width B:=it 36 B.
Definition bank e:=And(raw(e 2)(e 3))(And(raw(e 8)(e 5))(TypingProgram.model(e 6)(e 5)(Succ(e 8))(e 7))).
Definition setup e:=And(bank e)(And(Le(width(e 8))(e 6))(And(Le(e 4)(e 8))(route(e 2)(e 4)(e 8)))).
Definition ready e b n d s t:=And(fact(e 7)(Succ(e 6))(opcode_of b)[n;d;s;t])
 (And(Storage.paid(Add(e 8)d)s)(Storage.paid(Add(e 8)d)t)).
Definition goal e b n d s t:=Imp(Le(Add n d)(e 4))(ready e b n d s t).
Definition template b:=goal(fun i=>Var(4+i))b(Var 0)(Var 1)(Var 2)(Var 3).
Lemma small b:bounded(template b).
Proof. apply bounded_imp;[constructor|apply bounded_and;[apply fact_bounded|apply bounded_and;constructor]]. Qed.
Lemma instance e b n d s t:subst_formula(with_fields[n;d;s;t]e)(template b)=goal e b n d s t.
Proof. unfold template,goal,ready,raw_width;cbn[subst_formula];rewrite fact_subst,!Growth.paid_sub;cbn[subst_term];
 reflexivity. Qed.
Lemma setup_at e:subst_formula e(setup Var)=setup e.
Proof. unfold setup,bank,raw,TypingProgram.model,width,route,raw_width;cbn[subst_formula];
 rewrite !ArithmeticHornModelSubstitution.original_model_subst,ArithmeticLeastModelSubstitution.least_subst,
 ArithmeticHornModelSubstitution.relative_operator_subst;cbn[subst_term];rewrite !ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma old G e(F:derives G(setup e)):derives G(raw(e 2)(e 3)).
Proof. exact(and_left _ _ _(and_left _ _ _ F)). Qed.
Lemma dst G e(F:derives G(setup e)):derives G(raw(e 8)(e 5)).
Proof. exact(and_left _ _ _(and_right _ _ _(and_left _ _ _ F))). Qed.
Lemma physical_room G e(F:derives G(setup e)):derives G(Le(e 4)(e 8)).
Proof. exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ F))). Qed.
Lemma path G e(F:derives G(setup e)):derives G(route(e 2)(e 4)(e 8)).
Proof. exact(and_right _ _ _(and_right _ _ _(and_right _ _ _ F))). Qed.
Lemma into_raw G e x(F:derives G(setup e))(v:derives G(Le x(e 4))):derives G(Le x(e 8)).
Proof. exact(transitive _ _ _ _ v(physical_room _ _ F)). Qed.
Lemma into_regs G e x(F:derives G(setup e))(v:derives G(Le x(e 4))):derives G(Le x(register_width(e 8))).
Proof. eapply transitive;[exact(into_raw _ _ _ F v)|apply ArithmeticTermTowerBounds.increasing]. Qed.
Local Abbreviation field i a n:= (nth n(EquationProgram.fields i a)Zero).
Lemma install G e i a(F:derives G(setup e))(nd:derives G(Le(Add(a 0)(field i a 1))(e 4)))
 (s:derives G(Storage.paid(Add(e 8)(field i a 1))(field i a 2)))
 (t:derives G(Storage.paid(Add(e 8)(field i a 1))(field i a 3)))
 (regs:forall j,j<EquationRows.arity i->derives G(Le(a j)(register_width(e 8))))
 (children:derives G(EquationRows.rows(e 7)(Succ(e 6))(EquationProgram.child i a)))
 (original:derives G(EquationRows.rows(e 5)(Succ(e 8))(EquationProgram.syntax i a))):
 derives G(ready e(kind(output i a))(a 0)(field i a 1)(field i a 2)(field i a 3)).
Proof.
 pose(B:=into_raw _ _ _ F(part _ _ _ _ nd)).
 pose(N:=into_raw _ _ _ F(level _ _ _ _ nd)).
 pose(space:=and_left _ _ _(and_right _ _ _ F)).
 pose(M:=and_right _ _ _(and_right _ _ _(and_left _ _ _ F))).
 assert(physical:derives G(fact(e 7)(Succ(e 6))(EquationProgram.operation i)(EquationProgram.fields i a))).
 { apply(TypingRows.equation G(e 6)(e 5)(Succ(e 8))(e 7)i a M).
   - intros j small';eapply transitive;[exact(regs j small')|eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone 32 36 ltac:(lia))|exact space]].
   - exact children.
   - exact original.
   - set(d:=field i a 1)in *.
     pose(ex:=Storage.exponent(Add(e 8)d)).
     assert(size:derives G(Le(Exp(ArithmeticCallEnvelope.level 5 ex))(width(e 8)))).
     { 
       pose proof(Window.expression G(Exp(ArithmeticCallEnvelope.level 5(Storage.exponent(Add(Var 0)(Var 1)))))
        (fun j=>nth j[e 8;d]Zero)(e 8)36 ltac:(intros [|[|j]];first[apply reflexive|exact B|destruct j;apply zero])ltac:(vm_compute;lia))as price.
       cbn[subst_term]in price;rewrite ArithmeticCallEnvelope.level_subst in price;unfold Storage.exponent in price;
       cbn[subst_term]in price;rewrite ArithmeticNaturalTotality.ambient_subst in price;exact price. }
     eapply transitive;[|exact(transitive _ _ _ _ size space)].
     destruct i;apply ArithmeticCallEnvelope.call_bound;first[apply Storage.room|repeat split;first[exact(Envelope.field G(e 8)(a 0)d N)|exact(Envelope.field G(e 8)d d B)|exact s|exact t|exact tt]].
 }
 apply and_intro;[destruct i;exact physical|exact(and_intro _ _ _ s t)].
Qed.
