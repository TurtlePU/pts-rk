(** Compact the private weakening witness back to the caller's existing
    tables. Its labels follow from its certificate key. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticPairSquaring ArithmeticTermTowerBounds.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptOperandWeakening Require Result Install Conversion.
From ManuscriptCompactEntry Require Endpoint.
From ManuscriptCompactBinder Require Private Charge.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation sq:=ArithmeticPairSquaring.square.
Local Abbreviation ext:=TypingProgram.extend.
Local Abbreviation le G a b:=(derives G(Le a b)).
Local Ltac pack:=repeat match goal with |-Install.fit _ _ (_::_)=>apply Conversion.cons_fit | |-Install.fit _ _ []=>exact(Conversion.nil_fit _ _)end.
Local Ltac move_model mv h:=let a:=fresh in pose proof(mv _ h)as a;
 first[rewrite model_rename in a|rewrite TypingViews.model_ren in a|rewrite Conversion.labels_ren in a];exact a.
Local Ltac move_room mv h:=let a:=fresh in pose proof(mv _ h)as a;cbn [rename_formula]in a;rewrite ArithmeticTermTowerBounds.iterate_rename in a;exact a.

Lemma store G z W R V H L K U P X T Y M n D E c s h A g
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))(lab:derives G(CertificateLabels.model L K))
 (dst:derives G(model U P(Succ U)))(recv:derives G(TypingProgram.model X P(Succ U)T))(marks:derives G(CertificateLabels.model Y M))
 (old:derives G(Result.proof_at L K V H n D E c s h A g))
 (fit:Install.fit G z[n;D;E;sq c;s;A;g])
 (ur:le G(it 512 z)U)(xr:le G(it 512 z)X)(yr:le G(it 30 z)Y):
 derives G(Result.proof_at Y M X T n D E c s h A g).
Proof.
 eapply(Result.open_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ old);intros J f m q bound pair.
 rewrite Result.proof_ren;apply(Result.put _ _ _ _ _ _ _ _ _ _ _ _ _ q bound).
 apply(Endpoint.at_receiver J(rename_term f z)(rename_term f W)(rename_term f R)(rename_term f V)(rename_term f H)
  (rename_term f L)(rename_term f K)(rename_term f U)(rename_term f P));try assumption.
 - move_model m raw.
 - move_model m six.
 - move_model m lab.
 - move_model m dst.
 - move_model m recv.
 - move_model m marks.
 - pose(F:=Install.at_field _ _ _ fit);pack;first[exact(m _ (F 0))|exact(m _ (F 1))|exact(m _ (F 2))|
   exact(transitive _ _ _ _ bound(m _ (F 3)))|exact(m _ (F 4))|exact(m _ (F 5))|exact(m _ (F 6))].
 - move_room m ur.
 - move_room m xr.
 - move_room m yr.
Qed.

Theorem younger G z W R V H L K U P X T Y M n D E C j c s h A g u v B
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))(lab:derives G(CertificateLabels.model L K))
 (dst:derives G(model U P(Succ U)))(recv:derives G(TypingProgram.model X P(Succ U)T))(newlab:derives G(CertificateLabels.model Y M))
 (old:derives G(CertificateLabels.paired L K V H n D E c s h A g))
 (wf:derives G(VariablePremises.wf V H(Succ n)(ext D C)(ext E j)))
 (subj:derives G(fact R(Succ W)Shift[Zero;s;u]))(marks:derives G(fact R(Succ W)Shift[Zero;h;v]))
 (kind:derives G(fact R(Succ W)Shift[Zero;A;B]))
 (fit:Install.fit G z(Charge.fields n D E C j c u B g))
 (ur:le G(it 512 z)U)(xr:le G(it 512 z)X)(yr:le G(it 30 z)Y):
 derives G(Result.proof_at Y M X T(Succ n)(ext D C)(ext E j)c u v B g).
Proof.
 pose(F:=Install.at_field _ _ _ fit).
 eapply(Private.allocate G W R V H L K z n D E C j c s h A g u v B _ raw six lab old wf subj marks kind (F 1)(F 2)).
 intros J f m P' T' M' cap wr sr lr out;rewrite Result.proof_ren.
 eapply(store J(rename_term f z)_ _ _ _ _ _ (rename_term f U)(rename_term f P));[exact wr|exact sr|exact lr| | | |exact out| | | |].
 - move_model m dst.
 - move_model m recv.
 - move_model m newlab.
 - pack;first[exact(m _ (F 0))|exact(m _ (F 1))|exact(m _ (F 2))|exact(m _ (F 3))|
   exact(m _ (F 4))|exact(m _ (F 5))|exact(m _ (F 6))].
 - move_room m ur.
 - move_room m xr.
 - move_room m yr.
Qed.
Print Assumptions younger.
