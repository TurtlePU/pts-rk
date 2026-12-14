(** Recover the codomain of an actual operator classifier and execute its
    new full substitution with the operand supplied by the forward edge. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticProjectedRawInput ArithmeticExistingRawSubstitution
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTermTowerBounds ArithmeticSourceStageSelection ArithmeticEquality ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticSuccessorDeductions.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews GradeInduction TypingViews.
From ManuscriptDeletionSeed Require SeedRows.
From ManuscriptCompactContext Require Support.
From ManuscriptHitCaller Require Classifier CallerCodomain.
From ManuscriptHitCommon Require Edge.
From ManuscriptPricedInputs Require Receive.
From AgreementIntegration Require AgreementProductView.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation res:=ArithmeticExistingRawSubstitution.result.
Definition small V W:=Succ(Add V W).
Definition base V W:=it 512(small V W).
Definition stage V W:=it 153(base V W).
Lemma stage_ren V W f:rn f(stage V W)=stage(rn f V)(rn f W).
Proof. unfold stage,base;rewrite !ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma inclusion G V W:le G(Add V W)(stage V W).
Proof. eapply transitive;[apply successor_right,reflexive|]. eapply transitive;apply ArithmeticTermTowerBounds.increasing. Qed.
Lemma capacity G V W:le G(SeedRows.capacity(Add V W))(stage V W).
Proof. eapply transitive;[|apply (ArithmeticTermTowerBounds.increasing 153)].
 unfold SeedRows.capacity,Workspace.price,base;rewrite <-ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.monotone,successor_right,reflexive. Qed.
Definition prepared S P H n u B:=And(CallerCodomain.found S H n B)(res S P Zero u B).
Lemma prepared_ren S P H n u B f:rename_formula f(prepared S P H n u B)=
 prepared(rn f S)(rn f P)(rn f H)(rn f n)(rn f u)(rn f B).
Proof. unfold prepared;cbn[rename_formula];rewrite CallerCodomain.found_ren,ArithmeticExistingRawSubstitution.result_rename;reflexivity. Qed.
Local Opaque ArithmeticTermTowerBounds.iterate.
Lemma choose G V H W R P K n u B b w
 (src:derives G(raw W R))(joint:derives G(six V H W R))(dst:derives G(raw(stage V W)P))(recv:derives G(six(stage V W)K(stage V W)P))
 (cb:derives G(erases(stage V W)K(Succ n)B b))(cu:derives G(erases V H n u w))(bv:le G B W):
 derives G(res(stage V W)P Zero u B).
Proof.
 pose(s:=small V W);pose(rawsize:=ArithmeticAdditionCancellation.extend_right G V W).
 pose(nn:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 cu) rawsize).
 pose(uu:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 cu) rawsize).
 pose(bb:=transitive _ _ _ _ bv(ArithmeticDigitBounds.extend_left G V W)).
 assert(fee:le G(Support.width s)(stage V W)).
 { unfold stage,base;rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;lia. }
 pose(zs:=Support.scope _ _ _ _ _ _ _ s _ _ _ src joint dst fee(successor_right _ _ _ nn)(successor_right _ _ _ uu)cu).
 pose(bs:=Support.scope _ _ _ _ _ _ _ s _ _ _ dst recv dst fee(ArithmeticSuccessorDeductions.successor_monotone _ _ _ nn)(successor_right _ _ _ bb)cb).
 pose(inc:=ArithmeticTermTowerBounds.increasing 512 G s).
 eapply(ArithmeticProjectedRawInput.choose G(base V W)P n Zero u B dst).
 - exists(stage V W),P;split;assumption.
 - exists(stage V W),P;split;assumption.
 - apply zero.
 - exact(transitive _ _ _ _ (successor_right _ _ _ nn)inc).
 - exact(transitive _ _ _ _ (successor_right _ _ _ uu)inc).
 - exact(transitive _ _ _ _ (successor_right _ _ _ bb)inc).
Qed.
Theorem from_operator G W R V H P K n C E key F ca cb A B g oldU U oldY o w eu
 (raw0:derives G(raw W R))(src:derives G(six V H W R))(dst:derives G(raw(stage V W)P))(recv:derives G(six(stage V W)K(stage V W)P))
 (op:derives G(typed V H n C E key F(TypingProgram.prod ca cb A B)g))(old_cut:derives G(Receive.cut W R oldU B oldY))
 (edge:derives G(Edge.rows V H n oldU U o w eu)):derives G(prepared(stage V W)P K n U B).
Proof.
 pose(c:=Classifier.codomain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ raw0 src dst recv(capacity _ _ _)op).
 pose(operand:=and_left _ _ _(and_right _ _ _ edge)).
 pose(fit:=Workspace.field _ _ _ _ _ 2 old_cut).
 eapply(CallerCodomain.read _ _ _ _ _ _ c);intros J f m b formed;rewrite prepared_ren,stage_ren.
 pose proof(m _ raw0)as r;rewrite model_rename in r;pose proof(m _ src)as s;rewrite model_ren in s.
 pose proof(m _ dst)as r';rewrite model_rename,!stage_ren in r';pose proof(m _ recv)as s';rewrite model_ren,!stage_ren in s'.
 rewrite stage_ren in formed. pose proof(m _ operand)as u;unfold Edge.code in u;rewrite fact_rename in u.
 apply and_intro;[eapply CallerCodomain.put;exact formed|].
 exact(choose _ _ _ _ _ _ _ _ _ _ _ _ r s r' s' formed u(m _ fit)).
Qed.
Local Lemma successive G f S P u B T (cut:derives G(Receive.cut(shift_term(rn f S))(shift_term(rn f P))
 (shift_term(rn f u))(shift_term(rn f B))T)):derives G(Receive.cut(rn(fun i=>Datatypes.S(f i))S)
 (rn(fun i=>Datatypes.S(f i))P)(rn(fun i=>Datatypes.S(f i))u)(rn(fun i=>Datatypes.S(f i))B)T).
Proof. unfold shift_term in cut;repeat rewrite ArithmeticEquality.rename_term_comp in cut;exact cut. Qed.
Lemma read G S P H n u B Z (in_bank:derives G(prepared S P H n u B))
 (use:forall J f,moves G J f->forall T b,derives J(erases(rn f S)(rn f H)(Succ(rn f n))(rn f B)b)->
 derives J(Receive.cut(rn f S)(rn f P)(rn f u)(rn f B)T)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(CallerCodomain.read _ _ _ _ _ _ (and_left _ _ _ in_bank));intros J f mv b code.
 pose proof(mv _ (and_right _ _ _ in_bank))as made;rewrite ArithmeticExistingRawSubstitution.result_rename in made.
 eapply ex_elim;[exact made|];match goal with |-derives (?T::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder J T);pose(cut:=and_right _ _ _(here K T))end.
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(m _ code)as b';rewrite erases_ren in b'.
 cbn [rn]in b';repeat rewrite ArithmeticEquality.rename_term_comp in b'.
 exact(use _ _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ mv m)(Var 0)(shift_term b)b'
   (successive _ f S P u B (Var 0)cut)).
Qed.
Print Assumptions from_operator.
