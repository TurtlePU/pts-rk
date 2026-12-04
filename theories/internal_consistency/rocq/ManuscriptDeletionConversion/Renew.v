(** Renew the literal fourth field and both classifier erasures. The trace
    table and payload are the caller's, including at a nested conversion. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticSourceModelWitnesses.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptSignedSubstitution Require Inputs Endpoint Answer Frame Operand Scopes.
From ManuscriptErasureLifting Require Donor.
From ManuscriptErasureSubstitute Require RawWrites.
From ManuscriptDeletionConversion Require CutCodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation act f:=(mapped(rn f)).
Lemma wires_ren e n k z t b y f:rename_formula f(CutCodes.wires e n k z t b y)=
 CutCodes.wires(act f e)(rn f n)(rn f k)(rn f z)(rn f t)(rn f b)(rn f y).
Proof. unfold CutCodes.wires,Operand.cut;cbn[rename_formula];rewrite erases_ren,fact_rename;reflexivity. Qed.

Theorem fields G e n k u z A B C F s t d Z
 (bank:derives G(ManuscriptSignedSubstitution.Frame.setup e))(active:derives G(Operand.active e n k z))
 (eqn:derives G(fact(e 1)(Succ(e 0))Tree[Succ n;d;s;t]))
 (op:derives G(erases(e 10)(e 11)n u z))
 (left:derives G(erases(e 10)(e 11)(Succ n)A s))(right:derives G(erases(e 10)(e 11)(Succ n)B t))
 (lc:derives G(RawWrites.sub(e 8)(e 9)k u A C))(rc:derives G(RawWrites.sub(e 8)(e 9)k u B F))
 (lr:derives G(Le(Donor.width(Add n C))(e 8)))(ls:derives G(Le(Donor.width(Add n C))(e 10)))
 (rr:derives G(Le(Donor.width(Add n F))(e 8)))(rs:derives G(Le(Donor.width(Add n F))(e 10)))
 (use:forall J f,moves G J f->forall x y r,
  derives J(Le x(rn f(e 8)))->derives J(Le y(rn f(e 8)))->
  derives J(erases(rn f(e 10))(rn f(e 11))(rn f n)(rn f C)x)->
  derives J(erases(rn f(e 10))(rn f(e 11))(rn f n)(rn f F)y)->
  derives J(Answer.written(act f e)true(rn f n)r x y)->
  derives J(Answer.trace(act f e)(rn f d)r)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(scope:=Scopes.from_row G e true(Succ n)d s t(ManuscriptSignedSubstitution.Frame.get _ _ ManuscriptSignedSubstitution.Frame.six0 bank)(ManuscriptSignedSubstitution.Frame.get _ _ ManuscriptSignedSubstitution.Frame.old bank)eqn).
 pose(L:=CutCodes.choose G e n k u z A s C bank active(and_left _ _ _ scope)op left lc lr ls).
 pose(R:=CutCodes.choose G e n k u z B t F bank active(and_right _ _ _ scope)op right rc rr rs).
 eapply(CutCodes.take _ _ _ _ _ _ _ _ L);intros J f m x X.
 pose proof(m _ R)as R1;rewrite CutCodes.choice_ren in R1.
 eapply(CutCodes.take _ _ _ _ _ _ _ _ R1);intros I g mg y Y.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(fg:=fun i=>g(f i)). pose(mm:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m mg).
 pose proof(mg _ X)as X1;rewrite wires_ren in X1.
 unfold mapped,CutCodes.wires,Operand.cut in X1,Y;repeat rewrite rename_term_comp in X1,Y.
 pose proof(mm _ bank)as b;rewrite ManuscriptSignedSubstitution.Frame.setup_ren in b.
 pose proof(mm _ active)as live;rewrite Operand.active_ren in live.
 pose proof(mm _ eqn)as old;rewrite fact_rename in old.
 pose(cx:=and_left _ _ _ X1). pose(cy:=and_left _ _ _ Y).
 pose(l:=and_right _ _ _ X1). pose(r:=and_right _ _ _ Y).
 pose(out:=Endpoint.from_rows I(act fg e)true(rn fg n)(rn fg k)(rn fg z)(rn fg d)(rn fg s)(rn fg t)(rn g x)y b old live cx cy).
 pose(xfit:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 3 cx)(ManuscriptSignedSubstitution.Frame.get _ _ ManuscriptSignedSubstitution.Frame.cuts_raw b)).
 pose(yfit:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 3 cy)(ManuscriptSignedSubstitution.Frame.get _ _ ManuscriptSignedSubstitution.Frame.cuts_raw b)).
 eapply(Answer.take _ _ _ _ _ _ _ _ out);intros K h mh key price signed trace.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(mh _ l)as lc';rewrite erases_ren in lc'.
 pose proof(mh _ r)as rc';rewrite erases_ren in rc'.
 pose proof(mh _ xfit)as px;pose proof(mh _ yfit)as py;cbn[rename_formula]in px,py.
 unfold mapped,Answer.written,Answer.trace in signed,trace,px,py.
 unfold fg in *;cbn[nth]in px,py.
 repeat rewrite rename_term_comp in lc'. repeat rewrite rename_term_comp in rc'.
 repeat rewrite rename_term_comp in signed. repeat rewrite rename_term_comp in trace.
 repeat rewrite rename_term_comp in px. repeat rewrite rename_term_comp in py.
 exact(use _ _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ mm mh) _ _ key px py lc' rc' signed trace).
Qed.
Print Assumptions fields.
