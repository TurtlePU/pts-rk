(** Eliminate the actual physical substitution. Its above-cutoff clause
    supplies the written predecessor used by the output certificate. *)
From ManuscriptPassVariableDeletion Require Export Branches.
From ManuscriptErasureSubstitute Require VariableView.
From ManuscriptPassTelescope Require SurvivorStep.
From ManuscriptPassDeleted Require SelectedLookup.
From ManuscriptPassSubstitution Require GradeSplice.
From ManuscriptPassPreservation Require VariablePremises VariableCertificate.
From ManuscriptArithmeticTyping Require Import TypingViews TypingProgram GradeInduction HeadFacts.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptRoundPropagation Require Bank.
From PTSrk.SelfConsistency Require Import ArithmeticFactTransport ArithmeticArgumentPruning
  ArithmeticPositiveClosureSyntax ArithmeticRelativeHornActions ArithmeticSuccessorDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation moves := ArithmeticSourceModelWitnesses.extends.
Local Ltac carry mv p :=
  let h:=fresh "received" in pose proof (mv _ p) as h;
  unfold rows in h; rewrite fact_rename in h; cbn [map rename_term] in h;
  unfold var in h; rewrite ?ArithmeticArgumentPruning.unary_rename in h; exact h.
Lemma move_site G J f e (mv:moves G J f) (p:site G e) : site J (act f e).
Proof.
  constructor.
  - exact (move _ _ _ _ mv (raw_banks p)).
  - pose proof (mv _ (Branches.six p)) as m;rewrite model_ren in m;exact m.
  - pose proof (mv _ (Branches.marks p)) as m;unfold CertificateLabels.model in m;
    rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.operator_rename in m;exact m.
  - pose proof (mv _ (Branches.room p)) as m;rewrite VariableCertificate.room_ren in m;exact m.
  - pose proof (mv _ (Branches.mark_room p)) as m;cbn [rename_formula] in m;
    unfold Workspace.price in m;rewrite ArithmeticTermTowerBounds.iterate_rename in m;exact m.
  - pose proof (mv _ (Branches.wf p)) as m;rewrite VariablePremises.wf_ren in m;exact m.
  - pose proof (mv _ (Branches.survivors p)) as m;rewrite mapped_ren in m;exact m.
  - pose proof (mv _ (Branches.removed p)) as m;rewrite SelectedLookup.invariant_ren in m;exact m.
  - pose proof (mv _ (Branches.grades p)) as m;rewrite GradeSplice.mapped_ren in m;exact m.
  - pose proof (mv _ (Branches.operand p)) as m;rewrite pair_ren in m;exact m.
  - carry mv (Branches.full_sub p).
  - carry mv (Branches.mark_sub p).
  - carry mv (Branches.type_sub p).
Qed.

Lemma number_index G W R a i j (eq:derives G (Eq i j)) (d:derives G (fact R (Succ W) Natural [a;i])) :
  derives G (fact R (Succ W) Natural [a;j]).
Proof. eapply (ArithmeticFactTransport.transport _ _ _ _ [a;i]);[exact (eq_reflexivity _ _,(eq,tt))|exact d]. Qed.
Lemma grade_index G V H E i j g (eq:derives G (Eq i j)) (d:derives G (lookup V H E i g)) :
  derives G (lookup V H E j g).
Proof. eapply (ArithmeticFactTransport.transport _ _ _ _ [E;i;g]);[exact (eq_reflexivity _ _,(eq,(eq_reflexivity _ _,tt)))|exact d]. Qed.

Theorem cases G e i (p:site G e)
  (num:derives G (rows e 10 Natural [e 22;i])) (old:derives G (rows e 0 Lookup [e 13;i;e 23]))
  (grade:derives G (lookup (e 29) (e 30) (e 15) i (e 24))) : derives G (result e).
Proof.
  eapply (VariableView.cases G (e 10) (e 11) (e 17) (e 18) (e 22) i (e 25) _
    (raw _ _ p) num (Branches.full_sub p)); [intros J f mv side|intros J f mv eqi|intros J f mv idx j eqi side pred].
  all: rewrite result_ren;pose (q:=move_site _ _ _ _ mv p);
    pose proof (mv _ old) as l;unfold rows in l;rewrite fact_rename in l;
    pose proof (mv _ grade) as g;unfold lookup in g;rewrite fact_rename in g;
    pose proof (mv _ num) as a;unfold rows in a;rewrite fact_rename in a.
  - exact (below _ _ _ q side a l g).
  - exact (equal _ _ q (number_index _ _ _ _ _ _ eqi a) (lookup_index _ _ _ _ _ _ _ eqi l)
      (grade_index _ _ _ _ _ _ _ eqi g)).
  - pose (rev:=symmetry _ _ _ eqi).
    exact (above _ _ j idx q side (number_index _ _ _ _ _ _ rev a) pred (lookup_index _ _ _ _ _ _ _ rev l)
      (grade_index _ _ _ _ _ _ _ rev g)).
Qed.

(** The earlier six-rule model uses the source raw checker. Inversion
    recovers both lookups and the value of the written numeral. *)
Theorem from_certificate G e S H n (p:site G e)
  (src:derives G (TypingProgram.model S (e 1) (Succ (e 0)) H))
  (inc:derives G (Le S (e 29)))
  (cert:derives G (typed S H n (e 13) (e 15) (VariablePremises.proof_of (e 22))
                   (var (e 22)) (e 23) (e 24))) : derives G (result e).
Proof.
  eapply (VariablePremises.variable _ _ _ _ _ _ _ _ _ _ _ _ src cert).
  intros J f mv i _ g num old;rewrite result_ren.
  pose (q:=move_site _ _ _ _ mv p);pose (b:=raw_banks q).
  pose (wr:=transitive _ _ _ _ (sz _ _ b) (zw _ _ b)).
  pose proof (mv _ src) as m;rewrite model_ren in m.
  apply (cases J _ i q).
  - exact (copy J _ b 0 10 ltac:(simpl;auto) ltac:(simpl;tauto) wr Natural _ num).
  - exact old.
  - eapply (Bank.copy_fact _ TypingProgram.program);[exact (mv _ inc)|apply ArithmeticSuccessorDeductions.successor_monotone,wr|
      exact (ArithmeticModelCarrier.original_included _ _ _ _ _ wr (model_at b 0 ltac:(simpl;auto)) (raw _ _ q))|
      exact m|exact (six q)|exact g].
Qed.
Print Assumptions from_certificate.
