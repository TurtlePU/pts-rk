(** Select the two erased classifier cuts without selecting the new signed certificate. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticPairSquaring ArithmeticFusedSymbolicVectorClock
 ArithmeticCallArguments ArithmeticSourceStageSelection ArithmeticDomainSyntax.
From ManuscriptOperandWeakening Require Result.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews GradeInduction.
From ManuscriptProbeTelescope Require TypingInduction.
From AgreementIntegration Require AgreementRebase.
From ManuscriptErasureLifting Require Donor.
From ManuscriptPaidConversion Require OperandScope.
From ManuscriptSignedSubstitution Require Frame Operand Answer.
From ManuscriptDeletionWalk Require Import Invariant Rules Services Child Abstraction Walk.
From ManuscriptDeletionConversion Require Import Case Assemble Renew CutCodes.
From ManuscriptSignedSubstitution Require Scopes.
From ManuscriptConversionEntry Require Rows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation act f:=(mapped(rn f)).
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Theorem from_entry G p a w C z Z (D:Case.packet G p a w)(site:Case.entry G p a w C z)
 (use:forall J f,moves G J f->forall x y,
   derives J(Rows.data(act f p)(act f a)(act f w)(rn f C)(rn f z)x y)->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 destruct site as [[[[[[[fund hidden] small] op] fee] size] payl] payr].
 destruct D as [[[env par] old] fit].
 pose(req:=and_left _ _ _ par).
 assert(n:derives G(Eq(a 0)(Succ(w 1))))by(part req).
 assert(kn:derives G(Le(w 2)(w 1)))by(part req).
 assert(rc:derives G(cut p w(w 5)(a 4)(w 13)))by(part req).
 pose(b:=raw_banks _ p env). pose(raw:=model_at b 10 ltac:(simpl;tauto)).
 pose(source:=model_at b 0 ltac:(simpl;auto)).
 pose(six:=receiver _ p 0 _ eq_refl env).
 pose(inc:=transitive _ _ _ _ (sz _ _ b)(zw _ _ b)).
 pose(e:=machine p).
 pose(copy:=fun xs=>AgreementRebase.store G (p 3)(p 2)(p 0)(p 1)(p 12)(p 13)(p 14)(p 15) Code xs
  source raw inc(ManuscriptSignedSubstitution.Frame.get _ e ManuscriptSignedSubstitution.Frame.six0 fund)six(receiver _ p 10 _ eq_refl env)).
 pose(l:=ErasureFunctionViews.transport_input _ _ _ _ _ _ _ _ n (eq_reflexivity _ _) (copy _ (old 1 _ _ eq_refl))).
 pose(r:=ErasureFunctionViews.transport_input _ _ _ _ _ _ _ _ n (eq_reflexivity _ _) (copy _ (old 2 _ _ eq_refl))).
 pose(s:=ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _ n(eq_reflexivity _ _)(eq_reflexivity _ _)(eq_reflexivity _ _)(old 3 _ _ eq_refl)).
 pose(sc:=OperandScope.recover G (p 14)(p 15)(p 12)(p 13)(w 1)(w 5)z(p 26)(p 27)raw six op(Operand.donor G e fund)fee).
 pose(active:=and_intro _ _ _ kn(and_intro _ _ _ sc size)).
 pose(room:=transitive _ _ _ _ (receiver _ p 7 _ eq_refl env)(transitive _ _ _ _
   (ArithmeticTermTowerBounds.increasing 256 G(p 22))(receiver _ p 4 _ eq_refl env))).

 assert(base:derives G(Rows.base p a w C z)).
 { unfold Rows.base;repeat first[assumption|apply and_intro]. }
 pose(scope:=Scopes.from_row G e true(Succ(w 1))(a 6)(a 9)(a 10)(ManuscriptSignedSubstitution.Frame.get _ _ ManuscriptSignedSubstitution.Frame.six0 fund)(ManuscriptSignedSubstitution.Frame.get _ _ ManuscriptSignedSubstitution.Frame.old fund)s).
 pose(L:=CutCodes.choose G e (w 1)(w 2)(w 5)z(a 3)(a 9)C fund active(and_left _ _ _ scope)op l hidden payl(transitive _ _ _ _ payl room)).
 pose(R:=CutCodes.choose G e (w 1)(w 2)(w 5)z(a 4)(a 10)(w 13)fund active(and_right _ _ _ scope)op r rc payr(transitive _ _ _ _ payr room)).
 eapply(CutCodes.take _ _ _ _ _ _ _ _ L);intros J f m x X.
 pose proof(m _ R)as R1;rewrite CutCodes.choice_ren in R1.
 eapply(CutCodes.take _ _ _ _ _ _ _ _ R1);intros I g mg y Y.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(mm:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m mg).
 pose proof(mg _ X)as X1;rewrite Renew.wires_ren in X1.
 unfold mapped,CutCodes.wires,Operand.cut in X1,Y;repeat rewrite rename_term_comp in X1,Y.
 pose proof(mm _ base)as moved;rewrite Rows.base_ren in moved.
 exact(use _ _ mm (rn g x)y(and_intro _ _ _ moved(and_intro _ _ _ X1 Y))).
Qed.
Print Assumptions from_entry.
