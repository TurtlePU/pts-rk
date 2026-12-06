(** The full operand and its erasure each get one square per retained binder.
    The donor width is fixed by the deletion bank before the walk. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticSuccessorDeductions ArithmeticShiftPolynomial ArithmeticPairSquaring ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptProbeTelescope Require DomainRow.
From ManuscriptSignedSubstitution Require Frame Operand.
From ManuscriptErasureLifting Require Donor.
From AgreementIntegration Require AgreementRebase.
From ManuscriptDeletionConversion Require Case Bank.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation mach:=Case.machine.
Local Abbreviation cr:=ManuscriptSignedSubstitution.Frame.credit.
Local Abbreviation dom:=ManuscriptSignedSubstitution.Frame.domain.
Local Abbreviation get:=ManuscriptSignedSubstitution.Frame.get.
Definition cap (p:env):=Add(Succ(p 0))(dom(mach p)).
Definition width p:=Donor.width(cap p).
Definition held p H n t y:=And(Donor.active(width p)H n t y)
 (And(Le t(cr(mach p)n))(Le y(cr(mach p)n))).
Lemma cap_ren p f:rn f(cap p)=cap(act f p).
Proof. reflexivity. Qed.
Lemma width_ren p f:rn f(width p)=width(act f p).
Proof. unfold width;rewrite Donor.width_ren;reflexivity. Qed.
Lemma held_ren p H n t y f:rename_formula f(held p H n t y)=held(act f p)(rn f H)(rn f n)(rn f t)(rn f y).
Proof. unfold held;cbn[rename_formula];rewrite Donor.paired_ren,width_ren;reflexivity. Qed.
Lemma within G p n t (d:derives G(Le n(Succ(p 0))))(b:derives G(Le t(cr(mach p)n))):
 derives G(Le(Add n t)(cap p)).
Proof. apply ArithmeticAdditionOrder.monotone;[exact d|eapply transitive;[exact b|apply Double.mono,ArithmeticAdditionOrder.right_monotone,d]]. Qed.
Lemma square G p n t u (s:derives G(Le u(ArithmeticPairSquaring.square t)))(b:derives G(Le t(cr(mach p)n))):
 derives G(Le u(cr(mach p)(Succ n))).
Proof. unfold cr;eapply right_equality;[unfold Double.ceiling;do 2 apply exponential;
 apply symmetry,arithmetic,addition_successor|].
 eapply transitive;[exact s|apply Double.product;exact b]. Qed.
Lemma room G p (F:derives G(Bank.ready p)):
 (derives G(Le(width p)(p 12))*derives G(Le(width p)(p 14)))%type.
Proof.
 pose(M:=and_left _ _ _ F).
 pose(d:=dom(mach p)).
 assert(b:derives G(Le d(p 28))).
 { eapply transitive;[apply (ArithmeticTermTowerBounds.increasing 256)|].
   eapply transitive;[exact(get _ _ Frame.scope_bank M)|exact(get _ _ Frame.compact_cuts M)]. }
 assert(c:derives G(Le(cap p)(it 2(p 28)))).
 { apply ArithmeticTermTowerBounds.sum_bound;[|exact b].
   eapply transitive;[apply(Operand.bound_depth G (mach p)),reflexive|exact b]. }
 assert(x:derives G(Le(width p)(it 288(it 2(p 28))))).
 { eapply transitive;[apply Donor.width_height|apply ArithmeticTermTowerBounds.monotone,c]. }
 split; eapply transitive;[exact x| |exact x|].
 - rewrite <-ArithmeticTermTowerBounds.iterate_add;exact(and_right _ _ _ F).
 - change(derives G(Le(it (256+32)(it 2(p 28)))(p 14))).
   eapply transitive;[apply ArithmeticTermTowerBounds.monotone|rewrite ArithmeticTermTowerBounds.iterate_add;exact(get _ _ Frame.signed_space M)].
   eapply transitive;[|exact(get _ _ Frame.leaf_room M)];apply ArithmeticTermTowerBounds.height_monotone;lia.
Qed.
(** A real compact Code pays both initial bounds from its own address. *)
Lemma seed G p V H W R P L n t y (raw:derives G(model W R(Succ W)))
 (old:derives G(TypingProgram.model V R(Succ W)H))(small:derives G(Le V(p 30)))
 (dst:derives G(model(width p)P(Succ(width p))))(six:derives G(TypingProgram.model(width p)P(Succ(width p))L))
 (depth:derives G(Le n(Succ(p 0))))(code:derives G(erases V H n t y)):derives G(held p L n t y).
Proof.
 assert(c:derives G(Le V(cr(mach p)n))).
 { eapply transitive;[exact small|];eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply(ArithmeticTermTowerBounds.increasing 2)]. }
 pose(tiny:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 code)c).
 apply and_intro;[eapply Donor.start;[exact raw|exact old|exact dst|exact six|apply reflexive|apply within;assumption|exact code]|].
 exact(and_intro _ _ _ tiny(transitive _ _ _ _(Workspace.field _ _ _ _ _ 2 code)c)).
Qed.
(** The shift can come from any original table. The recipient retains the
    actual erased shift, the Code, and both renewed credit bounds. *)
Theorem advance G p P L W R n k t y u Z (dst:derives G(model(width p)P(Succ(width p))))
 (six:derives G(TypingProgram.model(width p)P(Succ(width p))L))(raw:derives G(model W R(Succ W)))
 (kn:derives G(Le k n))(depth:derives G(Le n(p 0)))(old:derives G(held p L n t y))(link:derives G(Donor.graph W R k t u))
 (use:forall J f,moves G J f->forall v,derives J(Donor.graph(width(act f p))(rn f P)(rn f k)(rn f y)v)->
  derives J(held(act f p)(rn f L)(Succ(rn f n))(rn f u)v)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(full:=square G p n t u (ArithmeticShiftPolynomial.bound _ _ _ _ _ _ raw link)(and_left _ _ _(and_right _ _ _ old))).
 pose(D:=ArithmeticSuccessorDeductions.successor_monotone _ _ _ depth).
 pose(before:=within _ _ _ _ (successor_right _ _ _ depth)(and_left _ _ _(and_right _ _ _ old))).
 pose(after:=within _ _ _ _ D full).
 pose(s:=Donor.enter _ _ _ _ _ _ _ _ _ _ _ _ dst six (reflexive _ _)raw before after kn(and_left _ _ _ old)link).
 eapply ex_elim;[exact s|].
 match goal with |-derives (?A::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(h:=here J A)end.
 apply(use _ S m(Var 0)).
 - rewrite <-width_ren;exact(and_left _ _ _(and_right _ _ _ h)).
 - apply and_intro;[rewrite <-width_ren;exact(and_right _ _ _(and_right _ _ _ h))|].
   apply and_intro;[exact(m _ full)|].
   eapply square;[exact(and_left _ _ _ h)|exact(m _ (and_right _ _ _(and_right _ _ _ old)))].
Qed.
Theorem at_site G p w P L z (F:derives G(Bank.ready p))(raw:derives G(model(width p)P(Succ(width p))))
 (six:derives G(TypingProgram.model(width p)P(Succ(width p))L))(depth:derives G(Le(w 1)(Succ(p 0))))
 (h:derives G(held p L(w 1)(w 5)z)):Bank.live G p w z.
Proof.
 pose(M:=and_left _ _ _ F);destruct(room _ _ F)as [r s].
 split;[split|exact(and_right _ _ _(and_right _ _ _ h))].
 - exact(AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ raw (get _ _ Frame.receiver M)r six(get _ _ Frame.six M)s(and_left _ _ _(and_left _ _ _ h))).
 - eapply transitive;[exact(and_left _ _ _(and_right _ _ _ h))|apply Double.mono,ArithmeticAdditionOrder.right_monotone,depth].
Qed.
Print Assumptions advance.
Print Assumptions at_site.
