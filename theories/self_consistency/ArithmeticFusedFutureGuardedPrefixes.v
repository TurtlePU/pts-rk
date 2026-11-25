(** Ordinary prefixes are guarded zero-cutoff insertions.  Recover their
    typing from the same guarded conclusion, constructing the insertion
    table at the requested amount. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainDeductions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticFiniteSetActions ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetReamount ArithmeticFusedFutureEntry ArithmeticFusedFutureTyping ArithmeticFusedFutureInsertions
 ArithmeticFusedFutureGuardedWorld.
Module ArithmeticFusedFutureGuardedPrefixes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation core:=ArithmeticFusedFutureGuardedWorld.core.
Local Abbreviation reach:=ArithmeticFusedFutureGuardedWorld.reach.
Local Abbreviation ren:=ArithmeticFusedFutureGuardedWorld.ren.
Local Abbreviation wall:=ArithmeticFusedFutureGuardedWorld.all.
Local Abbreviation out:=ArithmeticFusedFutureEntry.readout.
Local Abbreviation scope P n D:=(fact (scope_table (core P)) (Succ (scope_bound (core P))) Context [n;D]).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Definition window P I:=ArithmeticTypingOffsetReamount.at_amount (core P) (reach P) I.
Lemma window_ren P I f:rename_parameters f (window P I)=window (ren f P) (rename_term f I).
Proof. apply ArithmeticTypingOffsetReamount.at_amount_rename. Qed.
Definition ready P n D:=And (ArithmeticTypingOffsetSetup.conditions (core P))
 (And (Le (reach P) (amount (core P))) (And (Le (ArithmeticFusedFutureGuardedWorld.root P) n)
 (And (ArithmeticFusedFutureGuardedWorld.room P) (scope P n D)))).
Lemma ready_ren P n D f:rename_formula f (ready P n D)=ready (ren f P) (rename_term f n) (rename_term f D).
Proof. unfold ready;cbn [rename_formula];rewrite ArithmeticTypingOffsetSetup.conditions_rename,
 ArithmeticFusedFutureGuardedWorld.room_ren,fact_rename;reflexivity. Qed.
Definition widen G P I n D t A d E u V (r:derives G (ready P n D))
 (old:derives G (ArithmeticFusedFutureTyping.possible (window P I) n D t A d E u V)):
 derives G (ArithmeticFusedFutureTyping.possible (core P) n D t A d E u V).
Proof. apply and_intro;[eapply transitive;[field old|field r]|exact (and_right _ _ _ old)]. Defined.
Definition realized G P I n D t A d T E u V (r:derives G (ready P n D))
 (old:derives G (ArithmeticFusedFutureTyping.possible (window P I) n D t A d E u V))
 (bt:derives G (Le T (ArithmeticFiniteSetActions.capacity (Succ (context_bound (core P))))))
 (mt:derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticTypingOffsetReamount.at_amount (core P) d T))):
 derives G (ArithmeticFusedFutureGuardedWorld.possible P n D t A d T Zero E u V).
Proof.
 pose proof (ArithmeticFusedFutureInsertions.realized _ (core P) n D t A d T E u V
  ltac:(field r) (widen _ _ _ _ _ _ _ _ _ _ _ r old) bt mt) as plain.
 apply and_intro;[apply and_intro;[|field plain]|field (and_right _ _ _ plain)].
 eapply ArithmeticFusedFutureGuardedWorld.enter;
 [field r|apply eq_reflexivity|field old|field r|field old].
Defined.
Definition ordinary_at G P I n D t A d E u V (r:derives G (ready P n D))
 (prior:derives G (wall P n D t A))
 (old:derives G (ArithmeticFusedFutureTyping.possible (window P I) n D t A d E u V)):
 derives G (ArithmeticTypedEnvironmentSyntax.typing (out (core P)) (Add n d) E u V).
Proof.
 pose proof (renaming _ _ Datatypes.S r) as rr;rewrite ready_ren in rr.
 pose proof (renaming _ _ Datatypes.S prior) as ih;rewrite ArithmeticFusedFutureGuardedWorld.all_ren in ih.
 pose proof (renaming _ _ Datatypes.S old) as od;rewrite ArithmeticFusedFutureTyping.possible_ren,window_ren in od.
 eapply ex_elim;[exact (ArithmeticTypingOffsetReamount.construct _ (core P) d
  ltac:(field r) ltac:(eapply transitive;[field old|field r]))|].
 unfold shift_formula;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 eapply (ArithmeticFusedFutureGuardedWorld.use _ (ren Datatypes.S P) (shift_term n) (shift_term D)
  (shift_term t) (shift_term A) (shift_term d) (Var 0) Zero);
 [apply under;exact ih|eapply realized;[apply under;exact rr|apply under;exact od|
 eapply and_left;apply here|eapply and_right;apply here]].
Defined.
Definition ordinary G P I n D t A (r:derives G (ready P n D)) (prior:derives G (wall P n D t A)):
 derives G (ArithmeticFusedFutureTyping.all_prefixes (window P I) (out (core P)) n D t A).
Proof.
 pose proof (push 4 (ArithmeticFusedFutureTyping.box (window P I)) G _ r) as rr;
 unfold raise in rr;rewrite ready_ren in rr.
 pose proof (push 4 (ArithmeticFusedFutureTyping.box (window P I)) G _ prior) as ih;
 unfold raise in ih;rewrite ArithmeticFusedFutureGuardedWorld.all_ren in ih.
 apply introduce,imp_intro.
 change (up_parameters 4 (window P I)) with (rename_parameters (fun j=>4+j) (window P I));rewrite window_ren.
 eapply (ordinary_at _ (ren (fun j=>4+j) P));[apply under;exact rr|apply under;exact ih|apply here].
Defined.
End ArithmeticFusedFutureGuardedPrefixes.
Print Assumptions ArithmeticFusedFutureGuardedPrefixes.ordinary.
