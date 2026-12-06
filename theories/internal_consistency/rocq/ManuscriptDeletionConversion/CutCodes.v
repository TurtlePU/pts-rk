(** Keep the raw erased cut and six erasure on the same output number. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticFormulaActions ArithmeticDigitBounds ArithmeticAdditionCancellation.
From ManuscriptErasureLifting Require Compact Donor.
From ManuscriptErasureSubstitute Require RawWrites AnswerViews.
From ManuscriptFixedSubstitute Require Endpoint.
From ManuscriptSignedSubstitution Require Inputs Operand Frame Scopes.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation sh:=shift_term. Local Abbreviation act f:=(mapped(rn f)).
Definition wires(e:env)n k z t b y:=And(Operand.cut e k z b y)(erases(e 10)(e 11)n t y).
Definition choice(e:env)n k z t b:=BEx(e 6)(wires(mapped sh e)(sh n)(sh k)(sh z)(sh t)(sh b)(Var 0)).
Lemma choice_ren e n k z t b f:rename_formula f(choice e n k z t b)=
 choice(act f e)(rn f n)(rn f k)(rn f z)(rn f t)(rn f b).
Proof. unfold choice,BEx,wires,Operand.cut,erases,mapped;cbn[rename_formula];rewrite !fact_rename;
 cbn[map rename_term lift_rename];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma put G e n k z t b y(C:derives G(Operand.cut e k z b y))(E:derives G(erases(e 10)(e 11)n t y)):
 derives G(choice e n k z t b).
Proof. apply(ex_intro _ _ y);unfold inst,wires,Operand.cut,erases,mapped;cbn[subst_formula];rewrite !fact_subst;
 cbn[map subst_term replace_zero];rewrite !instantiate_shift_term;exact(and_intro _ _ _(Workspace.field _ _ _ _ _ 3 C)(and_intro _ _ _ C E)). Qed.
Lemma take G e n k z t b Z(C:derives G(choice e n k z t b))
 (use:forall J f,moves G J f->forall y,derives J(wires(act f e)(rn f n)(rn f k)(rn f z)(rn f t)(rn f b)y)->derives J(rename_formula f Z)):
 derives G Z.
Proof. eapply ex_elim;[exact C|];match goal with |-derives (?A::?J) _=>
 exact(use _ S(ArithmeticSourceModelWitnesses.under_binder G A)(Var 0)(and_right _ _ _(here J A)))end. Qed.

Theorem choose G e n k u z T b t
 (fund:derives G(Frame.setup e))(active:derives G(Operand.active e n k z))
 (sc:derives G(Scopes.sc(e 4)(e 5)(Succ n)b))
 (op:derives G(erases(e 10)(e 11)n u z))(cl:derives G(erases(e 10)(e 11)(Succ n)T b))
 (full:derives G(RawWrites.sub(e 8)(e 9)k u T t))
 (rawroom:derives G(Le(Donor.width(Add n t))(e 8)))(sixroom:derives G(Le(Donor.width(Add n t))(e 10))):
 derives G(choice e n k z t b).
Proof.
 pose(V:=e 10);pose(W:=e 8).
 eapply(Endpoint.construct G(Add V W)V(e 11)W(e 9)n k u z T b t _
  (ArithmeticAdditionCancellation.extend_right _ _ _)(ArithmeticDigitBounds.extend_left _ _ _)
  (Frame.get _ _ Frame.receiver fund)(Frame.get _ _ Frame.six fund)(and_left _ _ _ active)op cl full).
 intros J f P L y m raw six _ sub code;rewrite choice_ren.
 pose proof(m _ fund)as F;rewrite Frame.setup_ren in F.
 pose proof(m _ active)as A;rewrite Operand.active_ren in A.
 pose proof(m _ sc)as scope;unfold Scopes.sc in scope;rewrite fact_rename in scope.
 pose proof(m _ rawroom)as r;pose proof(m _ sixroom)as s;cbn[rename_formula]in r,s;rewrite Donor.width_ren in r,s.
 pose(e':=act f e).
 pose(local:=Inputs.copy_cut J e' _ P (rn f n)(rn f k)(rn f z)(rn f b)y F raw A scope sub).
 match type of code with derives _ (erases ?S ?K ?n0 ?t0 _) =>
 match type of raw with derives _ (model ?W0 ?P0 _) =>
 pose(a:=fun i=>nth i[S;K;W0;P0;Add n0 t0;e' 8;e' 9;e' 10;e' 11]Zero);
 pose(out:=Compact.same J a n0 t0 y(and_intro _ _ _ six(and_intro _ _ _ raw(and_intro _ _ _
 (Frame.get _ _ Frame.receiver F)(and_intro _ _ _(Frame.get _ _ Frame.six F)(and_intro _ _ _ r s))))) (reflexive _ _)code)
 end end.
 exact(put J e' _ _ _ _ _ y local(and_left _ _ _ out)).
Qed.
Print Assumptions choose.
