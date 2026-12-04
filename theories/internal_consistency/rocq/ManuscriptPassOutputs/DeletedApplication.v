(** The application case of substitution along a deleted telescope. Obtain
    the new dependent classifier from the five original operations, using
    a fixed receiver priced on the new body, argument and depth. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOrderDeductions
  ArithmeticTermTowerBounds ArithmeticSubstitutionInterchangeConstruction ArithmeticSubstitutionInterchangeModelBounds
  ArithmeticSubstitutionModelRecovery ArithmeticProjectedInputPrice ArithmeticOriginalModelExistence ArithmeticScopeCarrier ArithmeticShiftEnvelopes
  ArithmeticShiftOutputScope ArithmeticSubstitutionScope ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds
  ArithmeticModelCarrier ArithmeticSourceModelWitnesses ArithmeticFactTransport.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassJoins Require CertificateJoin.
From ManuscriptPassOutputs Require Retained.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.

Local Abbreviation raw W R:=(model W R (Succ W)). Local Abbreviation row W R:=(fact R (Succ W)).
Local Abbreviation sub W R a b z:=(row W R Substitute [Zero;a;b;z]).

(** The parameters are in the order of the two substitution paths. *)
Definition diagram C S n k z arg B U arg' B' lifted U' :=
  And (raw C S) (And (Le k n) (And (row C S Scope [Succ (Succ n);B])
  (And (row C S Scope [Succ n;arg]) (And (row C S Scope [n;z])
  (And (sub C S arg B U) (And (row C S Substitute [k;z;U;U'])
  (And (row C S Shift [Zero;z;lifted]) (And (row C S Substitute [Succ k;lifted;B;B'])
  (row C S Substitute [k;z;arg;arg']))))))))).
Local Abbreviation diag:=diagram.
Lemma diagram_ren C S n k z arg B U a b l t f : rename_formula f (diagram C S n k z arg B U a b l t) =
  diagram (rn f C) (rn f S) (rn f n) (rn f k) (rn f z) (rn f arg) (rn f B) (rn f U)
    (rn f a) (rn f b) (rn f l) (rn f t).
Proof. unfold diagram;cbn [rename_formula];rewrite model_rename,!fact_rename;reflexivity. Qed.
Local Abbreviation external:=ArithmeticSubstitutionInterchangeModelBounds.output.
Local Abbreviation scope_cap:=ArithmeticScopeCarrier.scope_limit.
Local Abbreviation shift_cap:=ArithmeticShiftEnvelopes.limit.
Definition scratch C:=Add (external C) (Add (scope_cap C) (shift_cap C)).
Lemma scratch_ren C f : rn f (scratch C) = scratch (rn f C).
Proof. unfold scratch;cbn [rename_term];rewrite ArithmeticSubstitutionInterchangeModelBounds.output_rename,
  ArithmeticScopeCarrier.scope_limit_rename,ArithmeticShiftEnvelopes.limit_rename;reflexivity. Qed.
Lemma cost G v : derives G (Le (ArithmeticSubstitutionModelRecovery.size v) (it 153 v)).
Proof. exact (ArithmeticProjectedInputPrice.raw_cost G v v (reflexive _ _)). Qed.

Local Lemma resident G C S W R T n k z arg B U arg' B' lifted U' v
  (data:derives G (diag C S n k z arg B U arg' B' lifted U')) (dest:derives G (raw W R))
  (aux:derives G (raw (scratch C) T)) (interchanged:derives G (sub (scratch C) T arg' B' U'))
  (nb:derives G (Le n v)) (ab:derives G (Le arg' v)) (bb:derives G (Le B' v))
  (room:derives G (Le (it 153 v) W)) : derives G (sub W R arg' B' U').
Proof.
  pose (s0:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G (scope_cap C) (shift_cap C))
    (ArithmeticDigitBounds.extend_left G (external C) (Add (scope_cap C) (shift_cap C)))).
  pose (l0:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G (scope_cap C) (shift_cap C))
    (ArithmeticDigitBounds.extend_left G (external C) (Add (scope_cap C) (shift_cap C)))).
  pose (src:=and_left _ _ _ data).
  pose (move:=fun op xs (d:derives G (row C S op xs))=>
    ArithmeticScopeCarrier.lift_fact G C (scratch C) S T op xs s0 src aux d).
  assert (uz:derives G (row C S Scope [n;z])) by field data.
  assert (shifted:derives G (row C S Shift [Zero;z;lifted])) by field data.
  pose (raised:=ArithmeticShiftOutputScope.output_scope _ _ _ _ _ n Zero z lifted src aux l0 (zero _ _) uz (move _ _ shifted)).
  assert (ck:derives G (Le k n)) by field data.
  eapply ArithmeticSubstitutionModelRecovery.recover;[exact aux|exact dest|exact (transitive _ _ _ _ (cost _ _) room)|apply zero|
    | |exact interchanged|exact nb|exact bb|exact ab].
  - eapply (ArithmeticSubstitutionScope.scope_substitute G C (scratch C) S T (Succ n) (Succ k) lifted B B' s0 src aux);
      [apply ArithmeticSuccessorDeductions.successor_monotone,ck|field data|exact raised|field data].
  - eapply (ArithmeticSubstitutionScope.scope_substitute G C (scratch C) S T n k z arg arg' s0 src aux);
      [exact ck|field data|exact (move _ _ uz)|field data].
Qed.
Local Lemma with_raw G B F (use:forall J f T,ArithmeticSourceModelWitnesses.extends G J f ->
  derives J (raw (rn f B) T) -> derives J (rename_formula f F)) : derives G F.
Proof. eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G B (Succ B))|].
  apply (use _ Datatypes.S (Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|eapply and_right;apply here]. Qed.
Local Lemma contains G C:derives G (Le (external C) (scratch C)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Qed.
Local Opaque scratch ArithmeticSubstitutionInterchangeModelBounds.output model fact.
Local Lemma install G C S W R n k z arg B U ar br l t v T
  (data:derives G (diag C S n k z arg B U ar br l t)) (dest:derives G (raw W R))
  (aux:derives G (raw (external C) T)) (row0:derives G (sub (external C) T ar br t))
  (nb:derives G (Le n v)) (ab:derives G (Le ar v)) (bb:derives G (Le br v))
  (room:derives G (Le (it 153 v) W)) : derives G (sub W R ar br t).
Proof.
  eapply (with_raw G (scratch C));intros J f T0 m fixed.
  rewrite fact_rename;cbn [map rename_term];rewrite scratch_ren in fixed.
  pose proof (m _ data) as d;rewrite diagram_ren in d.
  pose proof (m _ dest) as dst;pose proof (m _ aux) as src;rewrite model_rename in dst,src;cbn [rename_term] in dst,src;
    rewrite !ArithmeticSubstitutionInterchangeModelBounds.output_rename in src.
  pose proof (m _ row0) as physical;rewrite fact_rename in physical;cbn [map rename_term] in physical;
    rewrite ArithmeticSubstitutionInterchangeModelBounds.output_rename in physical.
  pose proof (m _ room) as fee;cbn [rename_formula] in fee;rewrite ArithmeticTermTowerBounds.iterate_rename in fee.
  eapply resident.
  - exact d.
  - exact dst.
  - exact fixed.
  - eapply (ArithmeticModelCarrier.original_fact J (external (rn f C)) (scratch (rn f C)) (rn f T) T0 Substitute);
      [apply contains|exact src|exact fixed|exact physical].
  - exact (m _ nb).
  - exact (m _ ab).
  - exact (m _ bb).
  - exact fee.
Qed.

Local Lemma read_interchanged G C ar br t Z (result:derives G (ArithmeticSubstitutionInterchangeConstruction.result C Zero ar br t))
  (use:forall J f T,ArithmeticSourceModelWitnesses.extends G J f ->
    derives J (raw (rn f (external C)) T) -> derives J (sub (rn f (external C)) T (rn f ar) (rn f br) (rn f t)) ->
    derives J (rename_formula f Z)) : derives G Z.
Proof. eapply ex_elim;[exact result|]. apply (use _ Datatypes.S (Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|
  eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here]. Qed.

Theorem square G C S W R n k z arg B U arg' B' lifted U' v
  (data:derives G (diag C S n k z arg B U arg' B' lifted U')) (dest:derives G (raw W R))
  (nb:derives G (Le n v)) (ab:derives G (Le arg' v)) (bb:derives G (Le B' v))
  (room:derives G (Le (it 153 v) W)) : derives G (sub W R arg' B' U').
Proof.
  pose (sq:=ArithmeticSubstitutionInterchangeConstruction.construct G C S n Zero k arg z lifted B U U' B' arg'
    ltac:(field data) (zero _ _) ltac:(field data) ltac:(field data) ltac:(field data) ltac:(field data)
    ltac:(field data) ltac:(field data) ltac:(field data) ltac:(field data) ltac:(field data)).
  eapply (read_interchanged _ _ _ _ _ _ sq);intros J f T m src materialized.
  rewrite fact_rename;cbn [map rename_term].
  rewrite ArithmeticSubstitutionInterchangeModelBounds.output_rename in src,materialized.
  pose proof (m _ data) as d;rewrite diagram_ren in d.
  pose proof (m _ dest) as r;rewrite model_rename in r.
  pose proof (m _ room) as fee;cbn [rename_formula] in fee;rewrite ArithmeticTermTowerBounds.iterate_rename in fee.
  exact (install J (rn f C) (rn f S) (rn f W) (rn f R) (rn f n) (rn f k) (rn f z) (rn f arg)
    (rn f B) (rn f U) (rn f arg') (rn f B') (rn f lifted) (rn f U') (rn f v) T
    d r src materialized (m _ nb) (m _ ab) (m _ bb) fee).
Qed.

(** Slots use Retained.address. The new full application, marks and classifier
    are the literal results of the two child deductions and the square. *)
Theorem application G C S W R TV TH LV LH (a:nat->term) k z arg B U lifted i rank v
  (data:derives G (diag C S (a 0) k z arg B U (a 8) (a 6) lifted (a 13)))
  (raw_model:derives G (raw W R)) (m:derives G (TypingProgram.model TV R (Succ W) TH))
  (labels:derives G (CertificateLabels.model LV LH)) (inc:derives G (Le W TV)) (labs:derives G (Le TV LV))
  (sm:Workspace.small G a v) (service:derives G (Le (it 153 v) W)) (room:derives G (Le (Workspace.price v) TV))
  (fn:derives G (CertificateLabels.paired LV LH TV TH (a 0) (a 1) (a 2) (a 9) (a 7) (a 11) (prod (a 3) (a 4) (a 5) (a 6)) rank))
  (operand:derives G (CertificateLabels.paired LV LH TV TH (a 0) (a 1) (a 2) (a 10) (a 8) (a 12) (a 5) i))
  (da:derives G (row W R Natural [a 3;i])) (cb:derives G (row W R Natural [a 4;a 15]))
  (mx:derives G (row W R Maximum [Succ i;a 15;rank])) :
  derives G (CertificateLabels.paired LV LH TV TH (a 0) (a 1) (a 2) (Retained.app_cert a)
    (ap (a 7) (a 8)) (ap (a 11) (a 12)) (a 13) (a 15)).
Proof.
  eapply CertificateJoin.application;[exact m|exact labels|exact inc|exact labs|exact fn|exact operand|
    exact da|exact cb|exact mx|exact (square _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v data raw_model (sm 0) (sm 8) (sm 6) service)|
    exact (transitive _ _ _ _ (Retained.paid _ Retained.application_type _ _ sm) room)|
    exact (transitive _ _ _ _ (Retained.paid _ Retained.application_label _ _ sm) (transitive _ _ _ _ room labs))].
Qed.
Print Assumptions square.
Print Assumptions application.
