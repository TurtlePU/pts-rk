(** A single original dependent-lookup insertion table, initialized from the
    six-rule target WF. Both table codes have explicit elementary bounds.
    Further lift queries use these same two codes. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticContextInsertionSyntax ArithmeticInsertionBaseSyntax
 ArithmeticFiniteSetActions ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticCallSyntax
 ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds ArithmeticContextInsertionBounds ArithmeticEquality ArithmeticCheckerFacts ArithmeticBinaryConstructors.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptErasureShift Require Import Resources.
From ManuscriptOperandWeakening Require Install Conversion.
From ManuscriptOperandInsertion Require TypeLookup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=TypingProgram.extend.
Local Abbreviation im:=ArithmeticContextInsertionSyntax.model.
Local Abbreviation path:=ArithmeticContextInsertionSyntax.insertion.
Local Abbreviation fee:=Workspace.price.
Lemma choose G V T W B z Z
 (use:forall J f,moves G J f->forall I,derives J(Le I(capacity(Succ(rn f V))))->
 derives J(im(rn f V)(rn f T)(Succ(rn f W))(rn f B)(Succ(rn f z))I(Succ(rn f V)))->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[exact(ArithmeticContextInsertionSyntax.exists_model G V T(Succ W)B(Succ z)(Succ V))|].
 match goal with |-derives (?F::?T) _=>exact(use _ S (ArithmeticSourceModelWitnesses.under_binder G F)(Var 0)
  (and_left _ _ _(here T F))(and_right _ _ _(here T F)))end.
Qed.
Theorem allocate G a n D C E b Z
 (fits:Install.fit G b[n;D;C])(well:derives G(VariablePremises.wf(a 10)(a 11)(Succ n)(ext D C)E))
 (use:forall J f,moves G J f->forall B I,
 derives J(Le B(capacity(Succ(fee(rn f b)))))->derives J(Le I(capacity(Succ(fee(rn f b)))))->
 derives J(im(fee(rn f b))(rn f(a 9))(Succ(rn f(a 8)))B(Succ(fee(rn f b)))I(Succ(fee(rn f b))))->
 derives J(path I(Succ(fee(rn f b)))(rn f n)(rn f D)Zero(ext(rn f D)(rn f C)))->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(t:=ArithmeticInsertionBaseSyntax.head(Var 0)(Var 1)(Var 2)).
 pose proof(Workspace.pay G t _ b ltac:(vm_compute;lia)(Install.at_field _ _ _ fits))as charge.
 unfold t in charge;rewrite ArithmeticInsertionBaseSyntax.head_subst in charge.
 eapply(TypeLookup.seed G _ _ n D C E (fee b) Z well charge);intros J f m B small root.
 eapply(choose J(rn f(fee b))(rn f(a 9))(rn f(a 8))B(rn f(fee b)));intros L h mv I ib table.
 pose(F:=fun i=>h(f i)).
 assert(step:moves G L F)by(intros A d;pose proof(mv _ (m _ d))as p;rewrite ArithmeticDomainSyntax.rename_formula_comp in p;exact p).
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(mv _ small)as bb;cbn[rename_formula]in bb.
 unfold capacity in bb,ib;cbn[rename_term]in bb,ib;
 rewrite !rename_term_comp in bb,ib,table;unfold Workspace.price in bb,ib,table;rewrite !ArithmeticTermTowerBounds.iterate_rename in bb,ib,table.
 repeat rewrite (rename_term_comp (a 9)) in table;repeat rewrite (rename_term_comp (a 8)) in table.
 apply(use L F step(rn h B)I bb ib table).
 pose proof(mv _ root)as head;rewrite ArithmeticCheckerFacts.fact_rename in head;cbn[map rename_term]in head;
 unfold ext in head;rewrite ArithmeticBinaryConstructors.binary_rename,!rename_term_comp in head;
 unfold Workspace.price in head;rewrite ArithmeticTermTowerBounds.iterate_rename in head.
 pose proof(Conversion.mapped_fit _ _ _ _ _ step fits)as sz.
 exact(TypeLookup.initial L (fun i=>rn F(a i))(fee(rn F b))I(fee(rn F b))(rn h B)(rn F b)(rn F n)(rn F D)(rn F C)
 table head sz(reflexive _ _)).
Qed.
Print Assumptions allocate.
