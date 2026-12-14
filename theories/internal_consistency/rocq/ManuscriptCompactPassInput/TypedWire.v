(** Single-sided pass pricing. The incoming typing pays the address.
    The two six histories and the pass history may all be independent. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticSourceModelWitnesses
 ArithmeticScopePolynomialRecovery ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptArithmeticTyping Require Import TypingViews GradeInduction TypingProgram.
From ManuscriptArithmeticPass Require Import DegreeProgram PassFunding PassRows RawViews PassExistenceStep.
From ManuscriptFixedPass Require Allocation.
From ManuscriptRoundPropagation Require Bank Supply.
From ManuscriptCompactPassInput Require Import HitMass ScopePrice Recover TypedInput Measured.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation env:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation cap:=ArithmeticScopePolynomialRecovery.capacity.
Local Abbreviation extl:=ArithmeticAdditionCancellation.extend_right.
Local Abbreviation extr:=ArithmeticDigitBounds.extend_left.
(** Fields 0..3 name the incoming six/raw pair, 4..7 the processed
    six/raw pair, and 8..11 the pass/raw pair. 12..19 are the pass wires
    and depth. The last ten fields are the two typing payloads. *)
Definition typed_at (e:env) post:=let i:=if post:bool then 4 else 0 in let j:=if post then 25 else 20 in
 typed(e i)(e(1+i))(e 19)(e j)(e(1+j))(e(2+j))(if post then e 16 else e 13)(e(3+j))(e(4+j)).
Definition real (e:env)(i:nat):=And(old(e(2+i))(e(3+i)))(TypingProgram.model(e i)(e(3+i))(Succ(e(2+i)))(e(1+i))).
Definition request (e:env):=And(real e 0)(And(real e 4)(And(old(e 10)(e 11))(And(table(e 8)(e 10)(e 11)(e 9))
 (And(pass(e 8)(e 9)(e 12)(e 13)(e 14)(e 16)(e 17)(e 18))(And(typed_at e false)(typed_at e true)))))).
Definition room (e:env):=Add(e 10)(Add(cap(address(e 19)(e 13)))(cap(address(e 19)(e 16)))).
Lemma request_ren e f:rename_formula f(request e)=request(lift f e).
Proof. unfold request,real,typed_at,typed,lift;cbn [rename_formula];rewrite !Allocation.old_ren,!model_ren,table_ren,pass_ren,!fact_rename;reflexivity. Qed.
Lemma room_ren e f:rn f(room e)=room(lift f e).
Proof. unfold room,lift;cbn [rn];rewrite !ArithmeticScopePolynomialRecovery.capacity_rename,!address_ren;reflexivity. Qed.
Local Ltac part h:=first [exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in part r].
Lemma joined G e M H (I:derives G(request e))(m:derives G(old(room e)M))(h:derives G(table(e 8)(room e)M H)):
 derives G(Le(e 16)(Q(e 0))).
Proof.
 pose(A:=and_left _ _ _ I);pose(B:=and_left _ _ _(and_right _ _ _ I)).
 assert(scoped:forall post,derives G(sc(room e)M(e 19)(if post:bool then e 16 else e 13))).
 { intros [|].
   - exact(TypedInput.scope G(e 4)(e 5)(e 6)(e 7)(e 19)(e 25)(e 26)(e 27)(e 16)(e 28)(e 29)
       (room e)M ltac:(part B) ltac:(part B) ltac:(part I) m(transitive _ _ _ _(extr _ _ _)(extr _ _ _))).
   - exact(TypedInput.scope G(e 0)(e 1)(e 2)(e 3)(e 19)(e 20)(e 21)(e 22)(e 13)(e 23)(e 24)
       (room e)M ltac:(part A) ltac:(part A) ltac:(part I) m(transitive _ _ _ _(extl _ _ _)(extr _ _ _))). }
 pose(copy:=Bank.move_pass G(e 8)(e 9)(e 10)(e 11)(e 8)H(room e)M(e 12)(e 13)(e 14)(e 16)(e 17)(e 18)
 (reflexive _ _)(extl _ _ _)ltac:(part I)m ltac:(part I)h ltac:(part I)).
 pose(a:=fun j=>nth j[room e;M;e 8;H;room e;M;e 12;e 19;e 13;e 14;e 16;e 17;e 18;e 0]Zero).
 apply(HitMass.scoped _ a).
 - apply and_intro;[exact m|apply and_intro;[exact(scoped false)|apply and_intro;[exact h|apply and_intro;[exact m|apply and_intro;[exact copy|exact(scoped true)]]]]].
 - exact(TypedInput.key G(e 0)(e 1)(e 19)(e 20)(e 21)(e 22)(e 13)(e 23)(e 24)ltac:(part I)).
Qed.
Lemma on_raw G e M (I:derives G(request e))(m:derives G(old(room e)M)):derives G(Le(e 16)(Q(e 0))).
Proof.
 eapply(Supply.open_one Supply.passes G(e 8)(room e)M);intros J f mv H _ pass_model.
 pose proof(mv _ I)as i;rewrite request_ren in i;pose proof(mv _ m)as raw;rewrite Allocation.old_ren,room_ren in raw.
 change(derives J(table(rn f(e 8))(rn f(room e))(rn f M)H)) in pass_model;rewrite room_ren in pass_model.
 exact(joined _ _ _ H i raw pass_model).
Qed.
Theorem priced G e (I:derives G(request e)):derives G(Le(e 16)(Q(e 0))).
Proof.
 eapply(PassFunding.open_original G(room e));intros J f mv M raw _.
 pose proof(mv _ I)as i;rewrite request_ren in i;rewrite room_ren in raw.
 exact(on_raw _ _ _ i raw).
Qed.
Print Assumptions priced.
