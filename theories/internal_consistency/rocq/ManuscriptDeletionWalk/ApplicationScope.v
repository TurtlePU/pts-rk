(** Recover either wire's original Scope in a receiver priced only on the
    visible depth and wire. Conversion spines may use an arbitrarily large
    old six model. All large scope services are local to the deduction. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTermTowerBounds
 ArithmeticProjectedRawInput ArithmeticSubstitutionModelRecovery.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptSignedShift Require Allocated Schedule.
From ManuscriptErasureShift Require Carrier Resources.
From ManuscriptErasureLifting Require Donor.
From ManuscriptOperandScope Require Classifier.
From ManuscriptErasureSubstitute Require RawWrites AnswerViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation md W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Local Abbreviation low:=ArithmeticSubstitutionModelRecovery.syntax_limit.
Local Lemma receiver_ren z f:rn f(Carrier.receiver z)=Carrier.receiver(rn f z).
Proof. unfold Carrier.receiver,Schedule.receiver,Schedule.shifts,Schedule.middle,Carrier.start;rewrite !ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Definition wire (family:bool)(s T:term):=if family then T else s.
Lemma wire_ren b s t f:rn f(wire b s t)=wire b(rn f s)(rn f t).
Proof. destruct b;reflexivity. Qed.
Lemma auxiliary G b V H W R D S B n C E c s T g U P L
 (raw:derives G(md W R))(old:derives G(six V H W R))(row:derives G(typed V H n C E c s T g))
 (dst:derives G(md D S))(space:derives G(Le(low B)D))(dn:derives G(Le n B))(dt:derives G(Le(wire b s T)B))
 (aux:derives G(md U P))(joint:derives G(six U L U P))(budget:derives G(Le(Carrier.receiver(Add V W))U)):
 derives G(RawWrites.scoped D S n(wire b s T)).
Proof.
 pose(z:=Add V W).
 eapply(Allocated.scratch G(Schedule.middle(Carrier.start z))(Schedule.shifts(Carrier.start z))).
 intros J f m M N mid high;rewrite AnswerViews.scope_ren,wire_ren.
 unfold Schedule.middle,Schedule.shifts,Carrier.start in mid,high;rewrite !ArithmeticTermTowerBounds.iterate_rename in mid,high.
 pose(a:=Carrier.params(rn f V)(rn f H)(rn f W)(rn f R)(rn f z)M N(rn f U)(rn f P)(rn f U)(rn f L)).
 pose proof(m _ raw)as src;pose proof(m _ old)as six0;pose proof(m _ aux)as target;pose proof(m _ joint)as six1;
 rewrite model_rename in src,target;rewrite model_ren in six0,six1.
 pose proof(m _ budget)as fee;cbn[rename_formula]in fee;rewrite receiver_ren in fee.
 assert(F:derives J(Resources.funded a)).
 { apply Carrier.ready;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left|exact fee|exact fee|].
   exact(and_intro _ _ _ six0(and_intro _ _ _ src(and_intro _ _ _ mid(and_intro _ _ _ high(and_intro _ _ _ target six1))))). }
 pose proof(m _ row)as input;unfold typed in input;rewrite fact_rename in input.
 pose(pair:=Classifier.scope J a (rn f n)(rn f C)(rn f E)(rn f c)(rn f s)(rn f T)(rn f g)F input).
 assert(obs:ArithmeticProjectedRawInput.scoped J(rn f n)(wire b(rn f s)(rn f T))).
 { exists(a 4),M;split;[exact mid|destruct b;first[exact(and_right _ _ _ pair)|exact(and_left _ _ _ pair)]]. }
 pose proof(m _ dst)as dest;rewrite model_rename in dest.
 pose proof(m _ space)as r;cbn[rename_formula]in r;rewrite ArithmeticSubstitutionModelRecovery.syntax_limit_rename in r.
 pose proof(m _ dt)as t;cbn[rename_formula]in t;rewrite wire_ren in t.
 apply(ArithmeticProjectedRawInput.small _ _ _ _ _ _ dest obs (successor_right _ _ _(m _ dn))(successor_right _ _ _ t)r).
Qed.
Theorem recover G b V H W R D S B n C E c s T g
 (raw:derives G(md W R))(old:derives G(six V H W R))(row:derives G(typed V H n C E c s T g))
 (dst:derives G(md D S))(space:derives G(Le(low B)D))(dn:derives G(Le n B))(dt:derives G(Le(wire b s T)B)):
 derives G(RawWrites.scoped D S n(wire b s T)).
Proof.
 eapply(Donor.aux G(Carrier.receiver(Add V W)));intros J f m P L aux six1;rewrite AnswerViews.scope_ren,wire_ren.
 pose proof(m _ raw)as src;pose proof(m _ old)as M;pose proof(m _ dst)as dest;rewrite model_rename in src,dest;rewrite model_ren in M.
 pose proof(m _ row)as d;unfold typed in d;rewrite fact_rename in d.
 pose proof(m _ space)as r;cbn[rename_formula]in r;rewrite ArithmeticSubstitutionModelRecovery.syntax_limit_rename in r.
 pose proof(m _ dt)as t;cbn[rename_formula]in t;rewrite wire_ren in t.
 rewrite receiver_ren in aux,six1.
 exact(auxiliary J b _ _ _ _ _ _ (rn f B)(rn f n)(rn f C)(rn f E)(rn f c)(rn f s)(rn f T)(rn f g)_ P L
 src M d dest r(m _ dn)t aux six1(reflexive _ _)).
Qed.
Print Assumptions recover.
