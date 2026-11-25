(** All readback subcertificates in the original observation checker share
    a single funded round interval. The source fields bound determines its
    initial digit. Every child history and every requested digit are chosen. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackFunctionSyntax ArithmeticReadbackScopeSyntax ArithmeticReadbackScopes ArithmeticReadbackScopeBounds ArithmeticOriginalModelExistence ArithmeticParallelPassBounds ArithmeticParallelPassExistence ArithmeticParallelPassObservation ArithmeticParallelRoundSortAgreement ArithmeticParallelRoundSyntax ArithmeticParallelRoundStep ArithmeticParallelRoundResources ArithmeticParallelRounds ArithmeticParallelRoundsCertificate ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticDigitTotality ArithmeticNormalHistorySyntax ArithmeticFusedZeroFrameWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticReadbackParallelWorld.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation nf:=ArithmeticNormalizedFacts.model.
Local Abbreviation op:=ArithmeticReadbackFunctionSyntax.op.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation last:=ArithmeticParallelRoundResources.last.
Local Abbreviation runs:=ArithmeticParallelPassBounds.runs.
Definition tables (p:nat->term) i:=p(11+i).
Definition world (p:nat->term):=ArithmeticParallelRoundSortAgreement.world (p 5) (tables p).
Definition read (p:nat->term) normal n t d u:=fact (p 1) (Succ(p 0)) (ArithmeticNormalizedProgram.slot (op normal)) [n;t;d;u].
Definition history (p:nat->term) n t y L:=ArithmeticNormalHistorySyntax.history (runs (p 5)) (p 15) n t y (p 10) L.
Definition digit (p:nat->term) L i z:=digitF L (Succ(runs (p 5))) i z.
Lemma read_rename p normal n t d u f:rename_formula f (read p normal n t d u)=read (ren f p) normal (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f u). Proof. apply fact_rename. Qed.
Lemma history_rename p n t y L f:rename_formula f (history p n t y L)=history (ren f p) (rename_term f n) (rename_term f t) (rename_term f y) (rename_term f L).
Proof. unfold history;rewrite ArithmeticNormalHistorySyntax.history_rename,ArithmeticParallelPassBounds.runs_rename;reflexivity. Qed.
Lemma digit_rename p L i z f:rename_formula f (digit p L i z)=digit (ren f p) (rename_term f L) (rename_term f i) (rename_term f z).
Proof. unfold digit;rewrite bounded_digit_rename;cbn [rename_term];rewrite ArithmeticParallelPassBounds.runs_rename;reflexivity. Qed.
Record settings G (p:nat->term):Type:=Ready {
 original:derives G (model (p 2) (p 3) (Succ(p 2)));observer:derives G (nf (p 0) (p 3) (Succ(p 2)) (p 1) (Succ(p 0)));
 prepared:derives G (ready (p 5) (tables p));segment:derives G (ArithmeticTowerSyntax.segment (p 4) (p 5) (p 6) (p 7));
 funded:derives G (Le (last (p 8) (p 10)) (p 4));front:derives G (digitF (p 7) (p 6) (p 8) (p 9));
 cover:derives G (Le (Add (p 0) (p 0)) (p 9))}.
Arguments prepared {G p} _.
Definition lift G p K f (m:move G K f) (F:settings G p):settings K (ren f p).
Proof. destruct F as [r n g s b w c];constructor.
 - pose proof (m _ r) as E;rewrite model_rename in E;exact E.
 - pose proof (m _ n) as E;rewrite ArithmeticNormalizedFacts.model_rename in E;exact E.
 - pose proof (m _ g) as E;rewrite ArithmeticParallelPassBounds.ready_rename in E;exact E.
 - pose proof (m _ s) as E;rewrite ArithmeticTowerRowSyntax.segment_rename in E;exact E.
 - exact (m _ b).
 - pose proof (m _ w) as E;rewrite bounded_digit_rename in E;exact E.
 - exact (m _ c).
Defined.
Definition frame G p (F:settings G p):derives G (ArithmeticParallelPassObservation.frame (world p)):=ArithmeticParallelRoundSortAgreement.frame G _ _ (prepared F).
Definition source_size G p normal n t d u (F:settings G p) (S:derives G (read p normal n t d u)):derives G (Le (Add n t) (p 9)).
Proof. eapply transitive;[apply ArithmeticAdditionOrder.monotone;apply reflects;[exact (field_bound G (p 1) (Succ(p 0)) _ [n;t;d;u] 0 S)|exact (field_bound G (p 1) (Succ(p 0)) _ [n;t;d;u] 1 S)]|exact (cover G p F)]. Defined.
Definition trace G p normal n t d u (F:settings G p) (S0:derives G (read p normal n t d u)):
 derives G (ArithmeticParallelRoundSyntax.trace (ArithmeticParallelRoundStep.setup (p 4) (p 5) (p 6) (p 7) n (tables p)) t (p 10)).
Proof.
 eapply (ArithmeticParallelRounds.run G (p 4) (p 5) (p 6) (p 7) n (tables p) (p 10) (p 8) (p 9) t);[exact (prepared F)|exact (segment G p F)|].
 pose (C:=ArithmeticReadbackScopeBounds.limit (p 2) (p 0)).
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G C (Succ C))|].
 unfold shift_formula;rewrite ArithmeticParallelRoundSyntax.input_rename.
 match goal with |-derives (?A::?K) _=>assert (m:move G (A::K) S) by (intros X H;apply under,renaming;exact H) end.
 pose (q:=ren S p);pose proof (lift G p _ S m F) as ff;pose proof (m _ S0) as rd;rewrite read_rename in rd.
 eapply (ArithmeticParallelRoundsCertificate.scoped_input _ (q 4) (q 5) (q 6) (q 7) (shift_term n) (tables q) (shift_term t) (q 10) (q 8) (q 9) (shift_term C) (Var 0));[exact (prepared ff)|eapply and_right;apply here|exact (segment _ _ ff)|exact (funded _ _ ff)|exact (front _ _ ff)|exact (m _ (source_size G p normal n t d u F S0))|].
 eapply (ArithmeticReadbackScopes.scoped _ (ArithmeticReadbackScopeSyntax.read_kind normal) false (q 0) (q 2) (shift_term C) (q 3) (q 1) (Var 0) (shift_term n) (shift_term t) (shift_term d) (shift_term u)).
 - unfold shift_term,C;rewrite ArithmeticReadbackScopeBounds.limit_rename;apply reflexive.
 - exact (original _ _ ff).
 - eapply and_right;apply here.
 - exact (observer _ _ ff).
 - rewrite ArithmeticReadbackScopeSyntax.read_operation;exact rd.
Defined.
Theorem choose G p normal n t d u Z (F:settings G p) (S0:derives G (read p normal n t d u))
 (go:forall K f,move G K f->forall y L,derives K (history (ren f p) (rename_term f n) (rename_term f t) y L)->derives K (rename_formula f Z)):derives G Z.
Proof.
 pose proof (trace G p normal n t d u F S0) as H;unfold ArithmeticParallelRoundSyntax.trace in H.
 eapply (eliminate 2 _);[|exact H];unfold raise.
 eapply (go _ (fun j=>2+j) (ArithmeticFusedZeroFrameWitnesses.raised 2 _ G _) (Var 1) (Var 0));apply here.
Defined.
Definition choose_digit G p L i Z (go:forall K f,move G K f->forall x,derives K (digit (ren f p) (rename_term f L) (rename_term f i) x)->derives K (rename_formula f Z)):derives G Z.
Proof. eapply (eliminate 1 L);[|exact (ArithmeticDigitTotality.total G L (Succ(runs(p 5))) i)];unfold raise.
 eapply (go _ (fun j=>1+j) (ArithmeticFusedZeroFrameWitnesses.raised 1 _ G _) (Var 0));unfold digit,ren;unfold shift_term;rewrite <-ArithmeticParallelPassBounds.runs_rename;apply here.
Defined.
End ArithmeticReadbackParallelWorld.
Print Assumptions ArithmeticReadbackParallelWorld.choose.
