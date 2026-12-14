(** Perform an operand shift in private tables. Their width may depend on the
    entire donor model. Only the squared proof key crosses the interface. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticSuccessorDeductions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptOperandWeakening Require Result Install Conversion.
From ManuscriptOperandWalk Require Endpoint.
From ManuscriptRoundPropagation Require Bank.
From ManuscriptCompactEntry Require Packet.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=TypingProgram.extend.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G t b:=(derives G(Le t b)).
Local Abbreviation left:=ArithmeticAdditionCancellation.extend_right.
Local Abbreviation right:=ArithmeticDigitBounds.extend_left.
Definition charge W V z:=Add(Add W V)z.
Definition width W V z:=it 1024(charge W V z).
Lemma width_ren W V z f:rn f(width W V z)=width(rn f W)(rn f V)(rn f z).
Proof. apply ArithmeticTermTowerBounds.iterate_rename. Qed.

(** The declaration WF and the three shifts belong to the same original
    and six tables as the active operand. Labels can have a separate width. *)
Theorem shift G W R V H L K z P T M n D E C j c s h A g u v B
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (lab:derives G(CertificateLabels.model L K))
 (old:derives G(CertificateLabels.paired L K V H n D E c s h A g))
 (wf:derives G(VariablePremises.wf V H(Succ n)(ext D C)(ext E j)))
 (subj:derives G(fact R(Succ W)Shift[Zero;s;u]))
 (marks:derives G(fact R(Succ W)Shift[Zero;h;v]))
 (kind:derives G(fact R(Succ W)Shift[Zero;A;B]))
 (dc:le G(ext D C)z)(ej:le G(ext E j)z)
 (newraw:derives G(model(width W V z)P(Succ(width W V z))))
 (newsix:derives G(TypingProgram.model(width W V z)P(Succ(width W V z))T))
 (newlab:derives G(CertificateLabels.model(width W V z)M)):
 derives G(Result.proof_at(width W V z)M(width W V z)T(Succ n)(ext D C)(ext E j)c u v B g).
Proof.
 pose(F:=charge W V z).
 pose(w:=transitive _ _ _ _(left G W V)(left G(Add W V)z)).
 pose(t:=transitive _ _ _ _(right G W V)(left G(Add W V)z)).
 pose(floor:=ArithmeticTermTowerBounds.increasing 1024 G F).
 pose(wr:=transitive _ _ _ _ w floor).
 pose(well:=Bank.copy_fact _ TypingProgram.program _ _ _ _ _ _ _ _ _ _
   (transitive _ _ _ _ t floor)(ArithmeticSuccessorDeductions.successor_monotone _ _ _ wr)
   (ArithmeticModelCarrier.original_included _ _ _ _ _ wr raw newraw)six newsix wf).
 apply(Endpoint.younger G V H W R F _ P _ T L K _ M n D E C j c s h A g u v B
   t w (Endpoint.bound _ _)(Endpoint.bound _ _)(Endpoint.bound _ _)raw six newraw newsix lab newlab).
 - pose(dx:=transitive _ _ _ _ dc(right G(Add W V)z)).
   pose(ex:=transitive _ _ _ _ ej(right G(Add W V)z)).
   apply Conversion.cons_fit;[eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact dx]|].
   apply Conversion.cons_fit;[eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact ex]|].
   apply Conversion.cons_fit;[exact dx|apply Conversion.cons_fit;[exact ex|apply Conversion.nil_fit]].
 - exact well.
 - exact old.
 - exact subj.
 - exact marks.
 - exact kind.
Qed.
Print Assumptions shift.

Theorem allocate G W R V H L K z n D E C j c s h A g u v B Z
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (lab:derives G(CertificateLabels.model L K))
 (old:derives G(CertificateLabels.paired L K V H n D E c s h A g))
 (wf:derives G(VariablePremises.wf V H(Succ n)(ext D C)(ext E j)))
 (subj:derives G(fact R(Succ W)Shift[Zero;s;u]))
 (marks:derives G(fact R(Succ W)Shift[Zero;h;v]))
 (kind:derives G(fact R(Succ W)Shift[Zero;A;B]))
 (dc:le G(ext D C)z)(ej:le G(ext E j)z)
 (use:forall J f,moves G J f->forall P T M,let F:=rn f(width W V z) in
 derives J(model F P(Succ F))->derives J(TypingProgram.model F P(Succ F)T)->
 derives J(CertificateLabels.model F M)->
 derives J(Result.proof_at F M F T(rn f(Succ n))(rn f(ext D C))(rn f(ext E j))
    (rn f c)(rn f u)(rn f v)(rn f B)(rn f g))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Packet.with_tables G(width W V z));intros J f m P T M _ _ _ orig typing labels.
 apply(use J f m P T M orig typing labels).
 rewrite width_ren in orig,typing,labels|-*.
 unfold ext;rewrite !ArithmeticBinaryConstructors.binary_rename.
 eapply shift;[| | | | | | | | | |exact orig|exact typing|exact labels].
 - pose proof(m _ raw)as a;rewrite model_rename in a;exact a.
 - pose proof(m _ six)as a;rewrite model_ren in a;exact a.
 - pose proof(m _ lab)as a;rewrite Conversion.labels_ren in a;exact a.
 - pose proof(m _ old)as a;rewrite Result.pair_ren in a;exact a.
 - pose proof(m _ wf)as a;rewrite VariablePremises.wf_ren in a;unfold ext in a;rewrite !ArithmeticBinaryConstructors.binary_rename in a;exact a.
 - pose proof(m _ subj)as a;rewrite fact_rename in a;exact a.
 - pose proof(m _ marks)as a;rewrite fact_rename in a;exact a.
 - pose proof(m _ kind)as a;rewrite fact_rename in a;exact a.
 - pose proof(m _ dc)as a;cbn [rename_formula]in a;unfold ext in a;rewrite ArithmeticBinaryConstructors.binary_rename in a;exact a.
 - pose proof(m _ ej)as a;cbn [rename_formula]in a;unfold ext in a;rewrite ArithmeticBinaryConstructors.binary_rename in a;exact a.
Qed.
Print Assumptions allocate.
