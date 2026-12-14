(** A normal digit pins the endpoint of the existing reverse history.
    The history length and digit index need not agree. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticWorkerBodyParallelProgram ArithmeticTypedSourceParallelContractum
 ArithmeticNormalHistorySyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticParallelHistoryInvariant ArithmeticParallelHistoryInvariantSyntax
 ArithmeticParallelNormalEndpoint ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses.
Module ArithmeticGuardedNormalSuffix.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Theorem pin G P q n t end0 len L i x z (m:derives G (conditions P))(q0:derives G (frame q))(normal:derives G (nf P n z))
 (h:derives G (hist(q 0)(q 5)n t end0 len L))(hi:derives G (Le i len))(d:derives G (digit L (Succ(q 0))i x))(eq0:derives G (Eq x z)):derives G (Eq end0 z).
Proof.
 eapply ex_elim;[exact (ArithmeticWorkerBodyParallelProgram.exists_model G Zero (syntax_table P)(Succ(syntax_bound P))(normal_table P)(Succ(normal_bound P)))|].
 match goal with |-derives (?F::?K) _=>pose (move:=ArithmeticSourceModelWitnesses.under_binder G F);pose (model0:=and_right _ _ _ (here K F)) end.
 pose proof (move _ m) as mm;rewrite conditions_rename in mm. pose proof (move _ normal) as nn;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nn.
 pose proof (move _ q0) as qq;rewrite ArithmeticParallelPassObservation.frame_rename in qq.
 pose proof (move _ h) as hh;rewrite ArithmeticNormalHistorySyntax.history_rename in hh.
 pose proof (move _ d) as dd;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in dd.
 pose (src:=ArithmeticTypedSourceParallelContractum.source (rename_parameters S P)(Var 0)).
 pose (cfg:=ArithmeticParallelHistoryInvariantSyntax.Config(rn S(q 0))(rn S(q 5))(rn S n)(rn S L)(rn S len)(rn S end0)(ArithmeticParallelHistoryInvariantSyntax.Pinned(rn S z))).
 eapply (ArithmeticParallelHistoryInvariant.suffix _ cfg (rn S i)(rn S x)).
 - eapply (ArithmeticParallelNormalEndpoint.seal _ src (ren S q));[apply and_intro;[exact (original_model _ _ mm)|apply and_intro;[exact (normal_model _ _ mm)|exact model0]]|exact qq|apply or_left;exact nn].
 - exact (ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ hh).
 - exact (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ hh).
 - exact (move _ hi).
 - exact dd.
 - exact (move _ eq0).
Qed.
End ArithmeticGuardedNormalSuffix.
Print Assumptions ArithmeticGuardedNormalSuffix.pin.
