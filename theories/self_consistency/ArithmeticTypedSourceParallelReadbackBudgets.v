(** Both endpoints of a checked weak, normal or atomic readback are valid
    sweep operands. Their arbitrary accepted histories remain within the
    stated destination row, independent of the readback and sweep tables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticDomainSyntax
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram
 ArithmeticReadbackScopeSyntax ArithmeticReadbackScopeBounds ArithmeticReadbackScopes ArithmeticOriginalModelExistence ArithmeticHereditaryNormalSetup
 ArithmeticParallelRoundResources ArithmeticParallelPassBounds ArithmeticParallelPassData ArithmeticParallelPassExistence ArithmeticParallelPassObservation
 ArithmeticTypedSourceParallelDigits ArithmeticNormalHistorySyntax ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticWorkerBodyEnvironment
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticFiniteSetActions.
Module ArithmeticTypedSourceParallelReadbackBudgets.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation last:=ArithmeticParallelRoundResources.last.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation act:=ArithmeticParallelPassObservation.ren.
Local Abbreviation scope:=ArithmeticParallelPassData.scope.
Local Abbreviation endpoint:=ArithmeticReadbackScopeSyntax.endpoint.
Definition read P kind n t d v:=ArithmeticCheckerFacts.fact (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot (ArithmeticReadbackScopeSyntax.operation kind)) [n;t;d;v].
Lemma read_rename P kind n t d v f:rename_formula f (read P kind n t d v)=read (rename_parameters f P) kind (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f v).
Proof. unfold read;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Definition read_scope G P kind out M p n t d v (K:derives G (conditions P)) (R:derives G (ready M p))
 (H:derives G (read P kind n t d v)) (X:derives G (Le (Add n (endpoint out t v)) M)):
 derives G (scope M p n (endpoint out t v)).
Proof.
 pose (B:=ArithmeticReadbackScopeBounds.limit (syntax_bound P) (normal_bound P)).
 pose proof (renaming _ _ Datatypes.S K) as kk;rewrite conditions_rename in kk.
 pose proof (renaming _ _ Datatypes.S R) as rr;rewrite ArithmeticParallelPassBounds.ready_rename in rr.
 pose proof (renaming _ _ Datatypes.S H) as hh;rewrite read_rename in hh.
 pose proof (renaming _ _ Datatypes.S X) as xx;cbn [rename_formula rename_term] in xx;rewrite ArithmeticReadbackScopeSyntax.endpoint_rename in xx.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G B (Succ B))|];unfold shift_formula;rewrite ArithmeticParallelPassData.scope_rename,ArithmeticReadbackScopeSyntax.endpoint_rename.
 pose (P1:=rename_parameters Datatypes.S P).
 eapply (ArithmeticParallelPassExistence.scoped _ (shift_term B) (Var 0));[eapply and_right;apply here|apply under;exact rr|apply under;exact xx|].
 eapply (ArithmeticReadbackScopes.scoped _ kind out (normal_bound P1) (syntax_bound P1) (shift_term B) (syntax_table P1) (normal_table P1) (Var 0));
 [unfold B,shift_term;rewrite ArithmeticReadbackScopeBounds.limit_rename;apply reflexive|apply original_model,under;exact kk|eapply and_right;apply here|apply normal_model,under;exact kk|apply under;exact hh].
Defined.
Theorem later G p q h M b T n x y l L j w k i z s c (R:derives G (ready M p)) (N:derives G (frame q))
 (S:derives G (ArithmeticTowerSyntax.segment h M b T)) (F:derives G (Le (last j i) s)) (B:derives G (Le s h))
 (H:derives G (ArithmeticNormalHistorySyntax.history (q 0) (q 5) n x y l L))
 (J:derives G (digitF T b j w)) (D:derives G (digitF T b s c))
 (X:derives G (Le (Add n x) w)) (U:derives G (scope M p n x))
 (I:derives G (Eq (Add k i) l)) (Z:derives G (digitF L (Succ (q 0)) k z)):
 derives G (And (Le (Add n z) c) (scope M p n z)).
Proof.
 pose proof (transitive _ _ _ _ F B) as A.
 pose proof (ArithmeticTowerRowSyntax.node_digits _ _ _ _ _ (ArithmeticTowerRowSyntax.segment_node _ _ _ _ _ _ S A)) as Q.
 pose proof (renaming _ _ Datatypes.S R) as rr;rewrite ArithmeticParallelPassBounds.ready_rename in rr.
 pose proof (renaming _ _ Datatypes.S N) as nn;rewrite ArithmeticParallelPassObservation.frame_rename in nn.
 pose proof (renaming _ _ Datatypes.S S) as ss;rewrite ArithmeticTowerRowSyntax.segment_rename in ss.
 pose proof (renaming _ _ Datatypes.S H) as hh;rewrite ArithmeticNormalHistorySyntax.history_rename in hh.
 pose proof (renaming _ _ Datatypes.S J) as jj;rewrite bounded_digit_rename in jj.
 pose proof (renaming _ _ Datatypes.S D) as dd;rewrite bounded_digit_rename in dd.
 pose proof (renaming _ _ Datatypes.S X) as xx;cbn [rename_formula rename_term] in xx.
 pose proof (renaming _ _ Datatypes.S U) as uu;rewrite ArithmeticParallelPassData.scope_rename in uu.
 pose proof (renaming _ _ Datatypes.S I) as ii;cbn [rename_formula rename_term] in ii.
 pose proof (renaming _ _ Datatypes.S Z) as zz;rewrite bounded_digit_rename in zz.
 pose proof (renaming _ _ Datatypes.S A) as aa;unfold last in aa;cbn [rename_formula rename_term] in aa.
 pose proof (renaming _ _ Datatypes.S F) as ff;unfold last in ff;cbn [rename_formula rename_term] in ff.
 pose proof (renaming _ _ Datatypes.S B) as bb;cbn [rename_formula] in bb.
 eapply ex_elim;[exact Q|];unfold shift_formula;cbn [rename_formula rename_term];rewrite ArithmeticParallelPassData.scope_rename.
 match goal with |-derives (?F0::?C) _=>pose proof (and_right _ _ _ (here C F0)) as d0;
 pose proof (ArithmeticTypedSourceParallelDigits.digit (F0::C) (act Datatypes.S p) (act Datatypes.S q) (shift_term h) (shift_term M) (shift_term b) (shift_term T) (shift_term n) (shift_term x) (shift_term y) (shift_term l) (shift_term L) (shift_term j) (shift_term w) (shift_term k) (shift_term i) (shift_term z) (Var 0)
 (under _ F0 _ rr) (under _ F0 _ nn) (under _ F0 _ ss) (under _ F0 _ aa) (under _ F0 _ hh) (under _ F0 _ jj) d0 (under _ F0 _ xx) (under _ F0 _ uu) (under _ F0 _ ii) (under _ F0 _ zz)) as C0 end.
 apply and_intro;[eapply transitive;[eapply and_left;exact C0|eapply ArithmeticWorkerBodyEnvironment.digit_order;[apply under;exact ss|apply under;exact ff|apply under;exact bb|exact d0|apply under;exact dd]]|eapply and_right;exact C0].
Qed.
Theorem read_digit G P kind out p q h M b T n t d v y l L j w k i z s c (K:derives G (conditions P)) (RD:derives G (read P kind n t d v))
 (R:derives G (ready M p)) (N:derives G (frame q)) (S:derives G (ArithmeticTowerSyntax.segment h M b T))
 (F:derives G (Le (last j i) s)) (B:derives G (Le s h))
 (H:derives G (ArithmeticNormalHistorySyntax.history (q 0) (q 5) n (endpoint out t v) y l L))
 (J:derives G (digitF T b j w)) (D:derives G (digitF T b s c))
 (X:derives G (Le (Add n (endpoint out t v)) w)) (I:derives G (Eq (Add k i) l)) (Z:derives G (digitF L (Succ (q 0)) k z)):
 derives G (And (Le (Add n z) c) (scope M p n z)).
Proof.
 eapply later;[exact R|exact N|exact S|exact F|exact B|exact H|exact J|exact D|exact X| |exact I|exact Z].
 eapply read_scope;[exact K|exact R|exact RD|eapply transitive;[exact X|eapply and_left;eapply ArithmeticTowerRowSyntax.node_value;[eapply ArithmeticTowerRowSyntax.segment_node;[exact S|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[exact F|exact B]]]|exact J]]].
Qed.
End ArithmeticTypedSourceParallelReadbackBudgets.
Print Assumptions ArithmeticTypedSourceParallelReadbackBudgets.read_scope.
Print Assumptions ArithmeticTypedSourceParallelReadbackBudgets.read_digit.
