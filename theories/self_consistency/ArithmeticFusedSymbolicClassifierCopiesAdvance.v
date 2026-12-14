(** Identify the copied operand chosen by the typing square with the
    operand of the real first beta step before advancing the classifier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassFunctionality
 ArithmeticLiftedPassAgreementEffects ArithmeticGuardedSubstitutionSweep ArithmeticFusedSymbolicClassifierCopies ArithmeticFusedSymbolicClassifierSquare
 ArithmeticFusedSymbolicClassifierAdvance ArithmeticSubstitutionInterchangeConstruction ArithmeticSubstitutionInterchangeModelBounds
 ArithmeticProjectedRawInput ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSymbolicClassifierCopiesAdvance.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation mod W R:=(model W R (Succ W)).
Local Abbreviation copy:=ArithmeticFusedSymbolicClassifierCopies.copy. Local Abbreviation output:=ArithmeticFusedSymbolicClassifierAdvance.output.
Local Abbreviation cap:=ArithmeticFusedSymbolicClassifierSquare.cap. Local Abbreviation result:=ArithmeticSubstitutionInterchangeConstruction.result.
Definition open_square G C x B old Z (H:derives G (result C Zero x B old))
 (go:forall J f W R,ext G J f->derives J (mod W R)->derives J (raw W R (rn f B)(rn f x)(rn f old))->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[exact H|];match goal with |-derives (?F::?L) _=>pose (obs:=and_right _ _ _ (here L F));eapply (go _ S _ (Var 0)(ArithmeticSourceModelWitnesses.under_binder G F));[eapply and_left;exact obs|eapply and_right;exact obs] end.
Defined.
Definition at_square G Q W R n B x xl v vl old Z (T:derives G (tables Q))(M:derives G (mod (Q 3)(Q 2)))
 (H:derives G (seen Q n x xl v vl))(mr:derives G (mod W R))(sub:derives G (raw W R B x old))(sb:sc G (Succ n) B)
 (I F U arg:term)(mf:derives G (mod I F))(arg_copy:derives G (raw I F arg U x))(su:sc G n U)(sa:sc G (Succ n)arg)
 (go:output G n B v old Z):derives G Z.
Proof.
 eapply (ArithmeticFusedSymbolicClassifierAdvance.scope_of G I F n arg U x Z mf arg_copy su sa);intros J f m sx.
 pose proof (m _ T) as tp;unfold tables in tp;cbn [rename_formula] in tp;rewrite ArithmeticLiftedPassProgram.model_ren in tp.
 pose proof (m _ M) as mm;rewrite model_rename in mm. pose proof (m _ H) as ss;rewrite ArithmeticLiftedPassFunctionality.seen_ren in ss.
 pose proof (m _ mr) as mw;rewrite model_rename in mw. pose proof (m _ sub) as sj;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in sj.
 exact (ArithmeticFusedSymbolicClassifierAdvance.from_sweep J _ _ _ _ _ _ _ _ _ _ _ tp mm ss mw sj
   (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sb)sx (ArithmeticFusedSymbolicClassifierAdvance.carry _ _ _ _ _ _ _ _ m go)).
Defined.
Theorem from_copies G p Q W R x old I F x0 xl v vl Z (T:derives G (tables Q))(M:derives G (mod (Q 3)(Q 2)))
 (H:derives G (seen Q (p 6)x0 xl v vl))(mr:derives G (mod W R))(square:derives G (copy p W R x old))
 (mf:derives G (mod I F))(physical:derives G (raw I F (p 9)(p 10)x0))
 (su:sc G (p 6)(p 10))(sb:sc G (Succ(p 6))(p 7))(sa:sc G (Succ(p 6))(p 9))
 (go:output G (p 6)(p 7)v old Z):derives G Z.
Proof.
 pose (same:=ArithmeticLiftedPassAgreementEffects.raw G W R I F (p 10)(p 9)x x0 mr mf (and_left _ _ _ square) physical).
 eapply (open_square G (cap W) x (p 7)old Z (and_right _ _ _ (and_right _ _ _ square)));intros J g C A m ma row.
 pose proof (m _ T) as tp;unfold tables in tp;cbn [rename_formula] in tp;rewrite ArithmeticLiftedPassProgram.model_ren in tp.
 pose proof (m _ M) as mm;rewrite model_rename in mm. pose proof (m _ H) as ss;rewrite ArithmeticLiftedPassFunctionality.seen_ren in ss.
 pose proof (m _ mf) as mw;rewrite model_rename in mw. pose proof (m _ physical) as sr;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in sr.
 assert (at0:derives J (raw C A (rn g(p 7))(rn g x0)(rn g old))).
 { eapply (ArithmeticFactTransport.transport _ _ _ Substitute [Zero;rn g x;rn g(p 7);rn g old]);[repeat split;first [apply eq_reflexivity|exact (m _ same)]|exact row]. }
 eapply (at_square J _ C A _ _ _ _ _ _ _ _ tp mm ss ma at0 (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sb)
 (rn g I)(rn g F)(rn g(p 10))(rn g(p 9)) mw sr (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m su)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sa)).
 exact (ArithmeticFusedSymbolicClassifierAdvance.carry _ _ _ _ _ _ _ _ m go).
Qed.
End ArithmeticFusedSymbolicClassifierCopiesAdvance.
Print Assumptions ArithmeticFusedSymbolicClassifierCopiesAdvance.from_copies.
