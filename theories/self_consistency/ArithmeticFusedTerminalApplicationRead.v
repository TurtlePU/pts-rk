(** Open the physical substitution and readback witnesses once. Their two
    hidden codes can then serve every terminal query of the captured app. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticArgumentPruning
 ArithmeticBinaryConstructors ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedFutureModalWorld ArithmeticFusedFutureModalProducts ArithmeticFusedCapturedSlots ArithmeticFusedTerminalApplication
 ArithmeticElementaryNaturalityResult ArithmeticReadbackWitness.
Module ArithmeticFusedTerminalApplicationRead.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation core:=ArithmeticFusedFutureGuardedWorld.core.
Local Abbreviation ren:=ArithmeticFusedFutureGuardedWorld.ren.
Local Abbreviation rn:=rename_term.
Local Abbreviation src P:=(ArithmeticTypingOffsetParameters.src_bound (core P)).
Local Abbreviation aux P:=(ArithmeticTypingOffsetParameters.src_aux (core P)).
Local Abbreviation syn P:=(ArithmeticTypingOffsetParameters.src_original (core P)).
Local Abbreviation app f u:=(binary StructuralCodes.TApp f u).
Local Abbreviation pi A B:=(binary StructuralCodes.TPi A B).
Local Abbreviation all:=ArithmeticFusedFutureGuardedWorld.all.
Local Abbreviation fields:=ArithmeticFusedTerminalApplication.fields.
Local Abbreviation slots:=ArithmeticFusedCapturedSlots.slots.
Local Abbreviation output P n D f u C:=(all P n D (app f u) C).
Local Abbreviation st P u B s:=(fact (syn P) (Succ (src P)) Substitute [Zero;u;B;s]).
Local Abbreviation certs P n u B C:=(ArithmeticElementaryNaturalityResult.result (src P) (syn P) (src P) (aux P) n u B C).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].

Lemma fields_ren P n D u A B C a av b bv q qu h:rename_formula h (fields P n D u A B C a av b bv q qu)=
 fields (ren h P) (rn h n) (rn h D) (rn h u) (rn h A) (rn h B) (rn h C) (rn h a) (rn h av)
 (rn h b) (rn h bv) (rn h q) (rn h qu).
Proof. unfold fields;cbn [rename_formula];rewrite ArithmeticFusedFutureModalProducts.domain_ren,
 ArithmeticFusedFutureModalProducts.codomain_ren,ArithmeticFusedFutureGuardedWorld.all_ren,!fact_rename;
 cbn [map rename_term];rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition inputs P n D f u A B C a av b bv q qu:=And (ArithmeticTypingOffsetSetup.conditions (core P))
 (And (all P n D f (pi A B)) (And (all P n D u A) (fields P n D u A B C a av b bv q qu))).
Lemma inputs_ren P n D f u A B C a av b bv q qu h:
 rename_formula h (inputs P n D f u A B C a av b bv q qu)=inputs (ren h P) (rn h n) (rn h D)
 (rn h f) (rn h u) (rn h A) (rn h B) (rn h C) (rn h a) (rn h av) (rn h b) (rn h bv) (rn h q) (rn h qu).
Proof. unfold inputs;cbn [rename_formula];rewrite ArithmeticTypingOffsetSetup.conditions_rename,!ArithmeticFusedFutureGuardedWorld.all_ren,
 fields_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition read G P n D f u A B C a av b bv q qu s
 (h:derives G (inputs P n D f u A B C a av b bv q qu)) (sub:derives G (st P u B s))
 (witness:derives G (ArithmeticReadbackWitness.witness (src P) (aux P) n s C)):derives G (output P n D f u C).
Proof.
 pose proof (renaming _ _ Datatypes.S h) as h';rewrite inputs_ren in h'.
 pose proof (renaming _ _ Datatypes.S sub) as st';rewrite fact_rename in st';cbn [map rename_term] in st'.
 unfold ArithmeticReadbackWitness.witness in witness;eapply ex_elim;[exact witness|].
 unfold shift_formula;rewrite ArithmeticFusedFutureGuardedWorld.all_ren,ArithmeticBinaryConstructors.binary_rename.
 eapply (ArithmeticFusedTerminalApplication.from_operands _ (ren Datatypes.S P) (shift_term n) (shift_term D) (shift_term f) (shift_term u) (shift_term A) (shift_term B) (shift_term C)
 (shift_term a) (shift_term av) (shift_term b) (shift_term bv) (shift_term q) (shift_term qu) (shift_term s) (Var 0));
 first [apply under;exact st'|apply under;field h'|eapply and_right;apply here].
Defined.
Definition from_result G P n D f u A B C a av b bv q qu
 (h:derives G (inputs P n D f u A B C a av b bv q qu))
 (computed:derives G (certs P n u B C)):derives G (output P n D f u C).
Proof.
 pose proof (renaming _ _ Datatypes.S h) as h';rewrite inputs_ren in h'.
 unfold ArithmeticElementaryNaturalityResult.result in computed;eapply ex_elim;[exact computed|].
 unfold shift_formula;rewrite ArithmeticFusedFutureGuardedWorld.all_ren,ArithmeticBinaryConstructors.binary_rename.
 eapply (read _ (ren Datatypes.S P)
 (shift_term n) (shift_term D) (shift_term f) (shift_term u) (shift_term A) (shift_term B) (shift_term C) (shift_term a) (shift_term av)
 (shift_term b) (shift_term bv) (shift_term q) (shift_term qu) (Var 0));
 [apply under;exact h'|eapply and_left;eapply and_right;apply here|
 eapply and_right;eapply and_right;eapply and_right;apply here].
Defined.
End ArithmeticFusedTerminalApplicationRead.
Print Assumptions ArithmeticFusedTerminalApplicationRead.from_result.
