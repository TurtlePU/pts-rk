(** A weak observation may use arbitrary independent finite tables.
    Only the visible scoped source is charged to the comparison graph. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticParallelPassBounds ArithmeticSuperdevelopment ArithmeticWorkerBodyParallelProgram ArithmeticWeakSuperdevelopment ArithmeticContextualBetaRules ArithmeticTypedSourceSuperReplaySupply ArithmeticTermTowerBounds.
Module ArithmeticWeakSuperdevelopmentReplay.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticParallelPassBounds.ArithmeticParallelPassBounds.
Local Abbreviation chk:=ArithmeticCheckerFacts.model.
Local Abbreviation nf:=ArithmeticNormalizedFacts.model.
Local Abbreviation fact:=ArithmeticCheckerFacts.fact.
Local Abbreviation super:=ArithmeticSuperdevelopment.model.
Local Abbreviation weak:=(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget).
Local Abbreviation budget:=ArithmeticContextualBetaRules.budget.
Local Abbreviation edge:=ArithmeticWorkerBodyParallelProgram.pass.
Theorem read G U C R T W A S H B F w n t c u
 (M:derives G (chk C R (Succ C))) (N:derives G (nf U R (Succ C) T (Succ U))) (MS:derives G (chk A S (Succ A)))
 (MH:derives G (super W S (Succ A) H)) (Bnd:derives G (Le (runs w) W)) (Raw:derives G (Le (raw w) A))
 (MB:derives G (chk B F (Succ B))) (X:derives G (Le (Add n t) w)) (SC:derives G (fact F (Succ B) ArithmeticCheckerProgram.Scope [n;t]))
 (E:derives G (fact T (Succ U) weak [n;t;c;u])):derives G (edge W H n t u).
Proof.
 pose proof (ArithmeticSuperdevelopment.exists_model G (budget U) R (Succ C)) as Q.
 eapply ex_elim;[exact Q|];unfold shift_formula;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename.
 match goal with |- derives (?P::?K) _=>pose proof (and_right _ _ _ (here K P)) as mdl end.
 unfold shift_term,budget in mdl;rewrite ArithmeticTermTowerBounds.iterate_rename in mdl.
 eapply (ArithmeticTypedSourceSuperReplaySupply.restrict _ (budget (shift_term U)) (shift_term C) (shift_term R) (Var 0)
 (shift_term W) (shift_term A) (shift_term S) (shift_term H) (shift_term B) (shift_term F) (shift_term w) (shift_term n) (shift_term t) (shift_term u)).
 - apply under;pose proof (renaming _ _ Datatypes.S M) as p;rewrite ArithmeticCheckerFacts.model_rename in p;exact p.
 - exact mdl.
 - apply under;pose proof (renaming _ _ Datatypes.S MS) as p;rewrite ArithmeticCheckerFacts.model_rename in p;exact p.
 - apply under;pose proof (renaming _ _ Datatypes.S MH) as p;rewrite ArithmeticSuperdevelopment.model_rename in p;exact p.
 - apply under;pose proof (renaming _ _ Datatypes.S Bnd) as p;cbn [rename_formula] in p;rewrite runs_rename in p;exact p.
 - apply under;pose proof (renaming _ _ Datatypes.S Raw) as p;cbn [rename_formula] in p;rewrite raw_rename in p;exact p.
 - apply under;pose proof (renaming _ _ Datatypes.S MB) as p;rewrite ArithmeticCheckerFacts.model_rename in p;exact p.
 - apply under;exact (renaming _ _ Datatypes.S X).
 - apply under;pose proof (renaming _ _ Datatypes.S SC) as p;rewrite ArithmeticCheckerFacts.fact_rename in p;exact p.
 - eapply (ArithmeticWeakSuperdevelopment.read _ (shift_term U) _ _ _ (shift_term T) _ _ _ (shift_term c) _);[exact mdl|apply reflexive| |].
   + apply under;pose proof (renaming _ _ Datatypes.S N) as p;rewrite ArithmeticNormalizedFacts.model_rename in p;exact p.
   + apply under;pose proof (renaming _ _ Datatypes.S E) as p;rewrite ArithmeticCheckerFacts.fact_rename in p;exact p.
Qed.
End ArithmeticWeakSuperdevelopmentReplay.
Print Assumptions ArithmeticWeakSuperdevelopmentReplay.read.
