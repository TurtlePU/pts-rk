(** A dependent application followed by a signed classifier conversion.
    The two physical certificates are written in both receiving tables. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From ManuscriptPassJoins Require CertificateJoin PassErasure.
From ManuscriptSourceSix Require Import ChurchCongruence.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows TypingViews GradeInduction.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptRoundPropagation Require Actions Bank.
From PTSrk.SelfConsistency Require Import ArithmeticTypedVariable ArithmeticContextInsertionSyntax ArithmeticCallSyntax ArithmeticFormulaActions ArithmeticArgumentPruning ArithmeticBinaryConstructors
  ArithmeticTermTowerBounds ArithmeticStandardProgressSetup ArithmeticPositiveClosureSyntax ArithmeticRelativeHornActions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation env := (nat->term).
Local Abbreviation pair := CertificateLabels.paired.
Local Abbreviation row W R := (fact R (Succ W)).
Local Abbreviation rn := rename_term.
(** n,D,E,ca,cb,A,B,f,u,cf,cu,hf,hu,U,new classifier,j,signed proof *)
Definition app_cert (a:env) := CertificateJoin.app_code (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10).
Definition cert (a:env) := CertificateJoin.conversion_code (a 13) (a 14) (app_cert a) (a 16).
Inductive write := application_type | application_label | converted_type | converted_label.
Definition address k (a:env) := match k with
  | application_type => CertificateJoin.type_address (a 0) (a 1) (a 2) (app_cert a) (ap (a 7) (a 8)) (a 13) (a 15)
  | application_label => CertificateJoin.label_address (app_cert a) (ap (a 11) (a 12))
  | converted_type => CertificateJoin.type_address (a 0) (a 1) (a 2) (cert a) (ap (a 7) (a 8)) (a 14) (a 15)
  | converted_label => CertificateJoin.label_address (cert a) (ap (a 11) (a 12))
  end.
Lemma paid G k a B (sm:Workspace.small G a B) : derives G (Le (address k a) (Workspace.price B)).
Proof.
  pose proof (Workspace.pay G (address k Var) a B ltac:(destruct k;vm_compute;lia) sm) as h.
  destruct k;unfold address,CertificateJoin.type_address,CertificateJoin.label_address in h |- *;
    rewrite ArithmeticCallSyntax.invoke_subst in h;cbn [map] in h;
    unfold cert,app_cert,CertificateJoin.conversion_code,CertificateJoin.app_code,node,ap in h;
    repeat first [rewrite ArithmeticContextInsertionSyntax.binary_subst in h|
      rewrite ArithmeticTypedVariable.unary_subst in h|rewrite TypingRows.codes_sub in h|progress cbn [map subst_term] in h];exact h.
Qed.

Theorem rebuild G W R TV TH LV LH a i rank X Y B
  (m:derives G (TypingProgram.model TV R (Succ W) TH)) (labels:derives G (CertificateLabels.model LV LH))
  (inc:derives G (Le W TV)) (labs:derives G (Le TV LV)) (sm:Workspace.small G a B)
  (room:derives G (Le (Workspace.price B) TV))
  (fn:derives G (pair LV LH TV TH (a 0) (a 1) (a 2) (a 9) (a 7) (a 11) (prod (a 3) (a 4) (a 5) (a 6)) rank))
  (arg:derives G (pair LV LH TV TH (a 0) (a 1) (a 2) (a 10) (a 8) (a 12) (a 5) i))
  (da:derives G (row W R Natural [a 3;i])) (cb:derives G (row W R Natural [a 4;a 15]))
  (mx:derives G (row W R Maximum [Succ i;a 15;rank]))
  (physical:derives G (row W R Substitute [Zero;a 8;a 6;a 13]))
  (lc:derives G (row TV TH Code [a 0;a 13;X])) (rc:derives G (row TV TH Code [a 0;a 14;Y]))
  (eqn:derives G (row TV TH Tree [a 0;a 16;X;Y])) :
  derives G (pair LV LH TV TH (a 0) (a 1) (a 2) (cert a) (ap (a 7) (a 8)) (ap (a 11) (a 12)) (a 14) (a 15)).
Proof.
  pose (at_six:=fun k=>transitive _ _ _ _ (paid G k a B sm) room).
  pose (at_marks:=fun k=>transitive _ _ _ _ (at_six k) labs).
  pose (child:=CertificateJoin.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    m labels inc labs fn arg da cb mx physical (at_six application_type) (at_marks application_label)).
  exact (CertificateJoin.conversion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m labels labs child
    lc rc eqn (at_six converted_type) (at_marks converted_label)).
Qed.
Print Assumptions paid.
Print Assumptions rebuild.

Local Abbreviation sh := shift_term.
Definition held LV LH TV TH n D E s h T g := BEx TV
  (pair (sh LV) (sh LH) (sh TV) (sh TH) (sh n) (sh D) (sh E) (Var 0) (sh s) (sh h) (sh T) (sh g)).
Lemma held_ren LV LH TV TH n D E s h T g f : rename_formula f (held LV LH TV TH n D E s h T g) =
  held (rn f LV) (rn f LH) (rn f TV) (rn f TH) (rn f n) (rn f D) (rn f E) (rn f s) (rn f h) (rn f T) (rn f g).
Proof. unfold held,BEx,CertificateLabels.paired,CertificateLabels.row,typed;cbn [rename_formula];
  rewrite !fact_rename;cbn [map rename_term lift_rename];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma put G LV LH TV TH n D E c s h T g (d:derives G (pair LV LH TV TH n D E c s h T g)) :
  derives G (held LV LH TV TH n D E s h T g).
Proof. apply (ex_intro _ _ c);unfold inst,CertificateLabels.paired,CertificateLabels.row,typed;cbn [subst_formula];
  rewrite !fact_subst;cbn [map subst_term replace_zero];rewrite !ArithmeticEquality.instantiate_shift_term;
  apply and_intro;[exact (Workspace.field _ _ _ _ _ 3 (and_left _ _ _ d))|exact d]. Qed.
Local Ltac carry mv given name := pose proof (mv _ given) as name;unfold CertificateLabels.paired,CertificateLabels.row,typed in name;
  cbn [rename_formula] in name;rewrite !fact_rename in name;cbn [map rename_term] in name;
  unfold prod,ap,sort in name;rewrite ?ArithmeticBinaryConstructors.binary_rename,?ArithmeticArgumentPruning.unary_rename in name.
Definition insert_proof (a:env) f d j := if Nat.eqb j 16 then d else rn f (a j).

(** The middle signed certificate may be existential in a smaller table.
    Its declared cap, together with the other written fields, pays both
    certificates and all four addresses in the common final receiver. *)
Theorem from_path G W R P L TV TH LV LH cap a i rank X Y B
  (old:derives G (TypingProgram.model P R (Succ W) L))
  (m:derives G (TypingProgram.model TV R (Succ W) TH)) (labels:derives G (CertificateLabels.model LV LH))
  (inc:derives G (Le W TV)) (six_inc:derives G (Le P TV)) (labs:derives G (Le TV LV))
  (sm:forall j,j<16->derives G (Le (a j) B)) (fee:derives G (Le cap B))
  (room:derives G (Le (Workspace.price B) TV))
  (fn:derives G (pair LV LH TV TH (a 0) (a 1) (a 2) (a 9) (a 7) (a 11) (prod (a 3) (a 4) (a 5) (a 6)) rank))
  (arg:derives G (pair LV LH TV TH (a 0) (a 1) (a 2) (a 10) (a 8) (a 12) (a 5) i))
  (da:derives G (row W R Natural [a 3;i])) (cb:derives G (row W R Natural [a 4;a 15]))
  (mx:derives G (row W R Maximum [Succ i;a 15;rank]))
  (physical:derives G (row W R Substitute [Zero;a 8;a 6;a 13]))
  (lc:derives G (row TV TH Code [a 0;a 13;X])) (rc:derives G (row TV TH Code [a 0;a 14;Y]))
  (eqn:derives G (PassErasure.path P L (a 0) cap X Y)) :
  derives G (held LV LH TV TH (a 0) (a 1) (a 2) (ap (a 7) (a 8)) (ap (a 11) (a 12)) (a 14) (a 15)).
Proof.
  eapply SignedFamily.open_answer;[exact eqn|];intros J f mv d db eqrow.
  rewrite held_ren;unfold ap;rewrite !ArithmeticBinaryConstructors.binary_rename.
  pose proof (mv _ old) as src;pose proof (mv _ m) as dst;rewrite model_ren in src,dst.
  pose proof (mv _ labels) as lab;unfold CertificateLabels.model in lab;
    rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.operator_rename in lab.
  pose proof (mv _ room) as price;cbn [rename_formula] in price;unfold Workspace.price in price;
    rewrite ArithmeticTermTowerBounds.iterate_rename in price.
  pose (fields:=fun j=>if Nat.ltb j 17 then insert_proof a f d j else Zero).
  assert (small:Workspace.small J fields (rn f B)).
  { intros j;unfold fields,insert_proof;destruct (Nat.ltb_spec0 j 17);
    [destruct (Nat.eqb_spec j 16);[exact (transitive _ _ _ _ db (mv _ fee))|exact (mv _ (sm j ltac:(lia)))]|apply zero]. }
  carry mv fn op. carry mv arg u. carry mv da num. carry mv cb num'. carry mv mx maxg.
  carry mv physical out_row. carry mv lc erased_l. carry mv rc erased_r.
  apply (put _ _ _ _ _ _ _ _ (cert fields)).
  eapply (rebuild J _ _ _ _ _ _ fields (rn f i) (rn f rank) (rn f X) (rn f Y) (rn f B));
    [exact dst|exact lab|exact (mv _ inc)|exact (mv _ labs)|exact small|exact price|exact op|exact u|
     exact num|exact num'|exact maxg|exact out_row|exact erased_l|exact erased_r|].
  eapply (Bank.copy_fact _ TypingProgram.program);[exact (mv _ six_inc)|apply reflexive|
    apply ArithmeticStandardProgressSetup.included_identity|exact src|exact dst|exact eqrow].
Qed.
Print Assumptions from_path.
