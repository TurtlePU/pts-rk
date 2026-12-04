(** Source and target registers for an operand whose original subject is
    a variable. The three shifts are literal rows, and only the classifying
    term is allowed to vary during conversion inversion. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticClauseInvariant ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution
 ArithmeticContextInsertionSyntax ArithmeticTypedVariable ArithmeticDigitSubstitution ArithmeticArgumentPruning ArithmeticFactTransport.
From ManuscriptErasureShift Require Import Resources Clause.
From ManuscriptArithmeticTyping Require Import TypingProgram GradeInduction.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptOperandWeakening Require SpineFrame Spine Install Conversion Newest.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation bnk:=SpineFrame.bank. Local Abbreviation ext:=TypingProgram.extend.
Definition registers(e:env):=[Succ(e 16);e 17;e 18;e 27;e 28;e 25;e 19;e 20;e 23;e 24;ext(e 17)(e 27);ext(e 18)(e 28)].
Definition facts(e:env):=[funded(bnk e);CertificateLabels.model(e 12)(e 13);CertificateLabels.model(e 14)(e 15);
 Le(Workspace.price(e 0))(e 14);Le(Workspace.price(e 0))(e 8);Eq(e 26)Zero;
 Eq(e 19)(ext(e 17)(e 27));Eq(e 20)(ext(e 18)(e 28));Eq(e 21)(var(e 29));
 graph(e 0)(e 7)Zero(var(e 29))(e 23);graph(e 0)(e 7)Zero(e 22)(e 24);
 fact(e 9)(Succ(e 8))Code[e 27];VariablePremises.wf(e 10)(e 11)(Succ(e 16))(ext(e 17)(e 27))(ext(e 18)(e 28))].
Definition form e:=And(ArithmeticClauseInvariant.formulas(facts e))
 (ArithmeticClauseInvariant.formulas(map(fun t=>Le t(e 0))(registers e))).
Lemma at_slot G (xs:list formula)i x(P:derives G(ArithmeticClauseInvariant.formulas xs))(occ:nth_error xs i=Some x):derives G x.
Proof. revert i P occ;induction xs as [|a xs ih];intros [|i]h eq0;try discriminate.
 - inversion eq0;subst;exact(and_left _ _ _ h).
 - eapply ih;[exact(and_right _ _ _ h)|exact eq0].
Qed.
Lemma listed G b xs (p:derives G(ArithmeticClauseInvariant.formulas(map(fun t=>Le t b)xs))):Install.fit G b xs.
Proof. induction xs;[apply Conversion.nil_fit|apply Conversion.cons_fit;[exact(and_left _ _ _ p)|apply IHxs;exact(and_right _ _ _ p)]]. Qed.
Lemma sub e:subst_formula e(form Var)=form e.
Proof. unfold form,facts,registers,VariablePremises.wf,graph,ShiftFrame.raw,CertificateLabels.model,Workspace.price;
 cbn[map ArithmeticClauseInvariant.formulas subst_formula];rewrite funded_sub,!ArithmeticLeastModelSubstitution.least_subst,
 !ArithmeticHornModelSubstitution.relative_operator_subst,!ArithmeticTermTowerBounds.iterate_subst,!fact_subst;cbn[map];
 unfold ext,var;rewrite !ArithmeticContextInsertionSyntax.binary_subst,!ArithmeticTypedVariable.unary_subst;reflexivity.
Qed.
Ltac slot h j:=exact(at_slot _ _ j _ (and_left _ _ _ h)eq_refl).
Lemma frame:Spine.gives_frame(form Var).
Proof. intros G e h;rewrite sub in h;constructor.
 - slot h 0. - slot h 1. - slot h 2. - slot h 3.
 - pose(lim:=listed _ _ _(and_right _ _ _ h));intros t occ;apply lim;cbn[registers In]in *;tauto.
 - eapply left_equality;[apply symmetry;slot h 5|apply zero].
Qed.
