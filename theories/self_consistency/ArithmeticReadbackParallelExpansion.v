(** A weak expansion may precede any strong readback certificate. Starting
    at either side is funded by the same original readback carrier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackScopeSyntax ArithmeticReadbackScopes ArithmeticReadbackScopeBounds ArithmeticOriginalModelExistence ArithmeticParallelPassBounds ArithmeticParallelPassData ArithmeticParallelPassExistence ArithmeticParallelPassObservation ArithmeticParallelRoundResources ArithmeticParallelRoundsCertificate ArithmeticParallelRoundSyntax ArithmeticParallelRoundStep ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticDigitTotality ArithmeticNormalReductionInvariant ArithmeticFusedZeroFrameWitnesses ArithmeticReadbackParallelWorld ArithmeticReadbackParallelCriterion ArithmeticSuperdevelopmentWeakEndpoint ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticReadbackParallelExpansion.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticReadbackParallelWorld.ArithmeticReadbackParallelWorld ArithmeticReadbackParallelCriterion.ArithmeticReadbackParallelCriterion.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation last:=ArithmeticParallelRoundResources.last.
Definition given p q n t d v:=fact (p 1) (Succ(p 0)) (ArithmeticNormalizedProgram.slot (ArithmeticReadbackScopeSyntax.operation q)) [n;t;d;v].
Definition weak p:=given p ArithmeticReadbackScopeSyntax.WeakRead.
Lemma weak_rename p n t d v f:rename_formula f (weak p n t d v)=weak (ren f p) (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f v). Proof. apply fact_rename. Qed.
Definition size G p q n t d v (F:settings G p) (W:derives G (given p q n t d v)):derives G (Le (Add n t) (p 9)).
Proof. eapply transitive;[apply ArithmeticAdditionOrder.monotone;apply reflects;[exact (field_bound G (p 1) (Succ(p 0)) _ [n;t;d;v] 0 W)|exact (field_bound G (p 1) (Succ(p 0)) _ [n;t;d;v] 1 W)]|exact (cover G p F)]. Defined.
Definition scope G p kind n t d v (F:settings G p) (W:derives G (given p kind n t d v)):derives G (ArithmeticParallelPassData.scope (p 5) (tables p) n t).
Proof.
 pose (C:=ArithmeticReadbackScopeBounds.limit (p 2) (p 0)).
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G C (Succ C))|].
 unfold shift_formula;rewrite ArithmeticParallelPassData.scope_rename.
 match goal with |-derives (?A::?K) _=>assert (m:mv G (A::K) S) by (intros X H;apply under,renaming;exact H) end.
 pose (q:=ren S p);pose proof (lift G p _ S m F) as ff;pose proof (m _ W) as rd;unfold given in rd;rewrite fact_rename in rd.
 do 3 eapply and_right;eapply (ArithmeticParallelRoundsCertificate.scoped_input _ (q 4) (q 5) (q 6) (q 7) (shift_term n) (tables q) (shift_term t) (q 10) (q 8) (q 9) (shift_term C) (Var 0));[exact (prepared ff)|eapply and_right;apply here|exact (segment _ _ ff)|exact (funded _ _ ff)|exact (front _ _ ff)|exact (m _ (size G p kind n t d v F W))|].
 eapply (ArithmeticReadbackScopes.scoped _ kind false (q 0) (q 2) (shift_term C) (q 3) (q 1) (Var 0) (shift_term n) (shift_term t) (shift_term d) (shift_term v)).
 - unfold shift_term,C;rewrite ArithmeticReadbackScopeBounds.limit_rename;apply reflexive.
 - exact (original _ _ ff).
 - eapply and_right;apply here.
 - exact (observer _ _ ff).
 - exact rd.
Defined.
Local Ltac carried m H law:=let e:=fresh in pose proof (m _ H) as e;rewrite law in e;exact e.
Definition agree G p n t d v y L a K (F:settings G p) (N:derives G (viewed p)) (W:derives G (weak p n t d v)) (T:derives G (history p n t y L)) (V:derives G (history p n v a K)) (Y:derives G (fixed p n y)):derives G (Eq y a).
Proof.
 eapply (eliminate 1 (p 7));[|exact (ArithmeticDigitTotality.total G (p 7) (p 6) (p 4))];unfold raise.
 match goal with |-derives ?C _=>assert (m:mv G C (fun j=>1+j)) by apply ArithmeticFusedZeroFrameWitnesses.raised end.
 pose (q:=ren (fun j=>1+j) p);pose proof (lift _ _ _ _ m F) as ff;
 eapply (ArithmeticSuperdevelopmentWeakEndpoint.endpoint _ (tables q) (world q) (world q) (q 4) (q 5) (q 6) (q 7) (up 1 n) (up 1 t) (up 1 y) (q 10) (up 1 L) (up 1 v) (up 1 a) (up 1 K) (q 8) (q 9) (q 4) (Var 0) (q 0) (q 2) (q 3) (q 1) (up 1 d) (q 19) (q 20) (q 21) (q 18) (q 22)).
 - exact (prepared ff). - apply (frame _ _ ff). - apply (frame _ _ ff). - exact (segment _ _ ff).
 - exact (funded _ _ ff). - apply reflexive. - exact (front _ _ ff). - apply here.
 - exact (m _ (size _ _ ArithmeticReadbackScopeSyntax.WeakRead _ _ _ _ F W)).
 - carried m (scope _ _ ArithmeticReadbackScopeSyntax.WeakRead _ _ _ _ F W) ArithmeticParallelPassData.scope_rename.
 - carried m T history_rename. - carried m V history_rename.
 - exact (original _ _ ff). - exact (observer _ _ ff). - carried m W weak_rename.
 - carried m N viewed_rename.
 - carried m Y fixed_rename.
Defined.
Definition result_of_tail G p n t d v u y L a K (F:settings G p) (N:derives G (viewed p)) (W:derives G (weak p n t d v)) (T:derives G (history p n t y L)) (V:derives G (history p n v a K)) (IH:derives G (row p true n v u)):derives G (result p true n u y L).
Proof.
 apply and_intro;[apply imp_intro|apply eq_reflexivity].
 assert (ff:settings (fixed p n y::G) p). { destruct F;constructor;apply under;assumption. }
 pose proof (agree _ p n t d v y L a K ff (under _ _ _ N) (under _ _ _ W) (under _ _ _ T) (under _ _ _ V) (here _ _)) as eq.
 eapply transitivity;[exact eq|]. eapply imp_elim;[eapply and_left;apply under;exact (use _ _ _ _ _ _ _ _ IH V)|].
 exact (ArithmeticNormalReductionInvariant.move _ _ _ n n y a (eq_reflexivity _ _) eq (here _ _)).
Defined.
Definition expand G p n t d v c u (F:settings G p) (N:derives G (viewed p)) (W:derives G (weak p n t d v)) (C:derives G (read p true n v c u)) (IH:derives G (row p true n v u)):derives G (row p true n t u).
Proof.
 apply build;intros K f m y L T;pose (q:=ren f p);pose proof (lift _ _ _ _ m F) as ff;pose proof (m _ C) as cc;rewrite read_rename in cc.
 eapply (choose K q true (rename_term f n) (rename_term f v) (rename_term f c) (rename_term f u) _ ff cc);intros A g h a B V;rewrite result_rename.
 eapply (result_of_tail A (ren g q) _ _ (rename_term g (rename_term f d)) _ _ _ _ a B);[exact (lift _ _ _ _ h ff)| | | |exact V|].
 - pose proof (h _ (m _ N)) as nn;rewrite !viewed_rename in nn;exact nn.
 - pose proof (h _ (m _ W)) as ww;rewrite !weak_rename in ww;exact ww.
 - carried h T history_rename.
 - pose proof (h _ (m _ IH)) as ii;rewrite !row_rename in ii;exact ii.
Defined.
End ArithmeticReadbackParallelExpansion.
Print Assumptions ArithmeticReadbackParallelExpansion.expand.
