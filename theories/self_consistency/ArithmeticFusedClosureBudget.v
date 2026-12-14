(** A captured atomic environment grows at its ORIGINAL source arity.
    All arguments use one fixed value bound, so repeated append keeps the
    existing reset allowance instead of iterating the replay price. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticFormulaActions ArithmeticCheckerProgram
 ArithmeticBinaryConstructors ArithmeticPairEnvelope ArithmeticVariableListBounds ArithmeticExponentLaws ArithmeticExponentialSlack
 ArithmeticNumericSlack ArithmeticFusedRankOneReplaySyntax ArithmeticFusedRankOneResetReplay ArithmeticFusedAtomicAppendBudget
 ArithmeticFusedZeroSelection ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticEnvironmentShiftPolynomial
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryFacts ArithmeticHereditaryProgram ArithmeticPolynomialShiftEnvelope
 ArithmeticNumericSlack ArithmeticShiftEnvelopes ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticShiftPolynomial ArithmeticCheckerFacts.
Module ArithmeticFusedClosureBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticPairEnvelope.ArithmeticPairEnvelope
 ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Local Abbreviation val:=ArithmeticFusedRankOneReplaySyntax.sibling.
Local Abbreviation allowance:=ArithmeticFusedAtomicAppendBudget.budget.
Local Abbreviation expn:=ArithmeticVariableListBounds.exponent.
Definition stored V k E:=envelope (expn V k) E.
Lemma stored_bounded V k E:bounded (stored V k E).
Proof. constructor. Qed.
Lemma stored_ren V k E f:rename_formula f (stored V k E)=stored (rename_term f V) (rename_term f k) (rename_term f E).
Proof. unfold stored;rewrite ArithmeticCallEnvelope.envelope_rename,ArithmeticVariableListBounds.exponent_rename;reflexivity. Qed.
Lemma stored_sub V k E f:subst_formula f (stored V k E)=stored (subst_term f V) (subst_term f k) (subst_term f E).
Proof. unfold stored;rewrite ArithmeticNaturalTotality.envelope_subst,ArithmeticVariableListBounds.exponent_subst;reflexivity. Qed.
Definition extend G V k E u (HE:derives G (stored V k E)) (HU:derives G (Le u V)):
 derives G (stored V (Succ k) (binary GExtend E u)).
Proof.
 eapply enlarge.
 - eapply transitive;[apply ArithmeticExponentialSlack.binary_exponential|].
   apply ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_four_gap.
   eapply right_equality;[apply symmetry;apply arithmetic,addition_successor|apply reflexive].
 - apply pair_envelope;[eapply enlarge;[apply next_increases|apply ArithmeticVariableListBounds.literal_envelope;cbn;lia]|].
   apply pair_envelope;[exact HE|exact (ArithmeticVariableListBounds.field_envelope _ V k u HU)].
Defined.
Definition square G V q E F (BF:derives G (Le F (Mul E E))) (HE:derives G (stored V q E)):
 derives G (stored V (Succ q) F).
Proof.
 eapply enlarge.
 - eapply transitive;[apply ArithmeticExponentialSlack.binary_exponential|].
   apply ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_four_gap.
   eapply right_equality;[apply symmetry;apply arithmetic,addition_successor|apply reflexive].
 - eapply ArithmeticPolynomialShiftEnvelope.below.
   + exact BF.
   + eapply enlarge;[apply ArithmeticCallEnvelope.next_increases|].
     apply ArithmeticPolynomialShiftEnvelope.square;exact HE.
Defined.
Definition shift G N V q E F
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N))
 (SH:derives G (ArithmeticHereditaryFacts.fact (ArithmeticHereditaryNormalSetup.worker_table N)
 (Succ (ArithmeticHereditaryNormalSetup.worker_bound N)) ArithmeticHereditaryProgram.EnvShift [E;F]))
 (HE:derives G (stored V q E)):derives G (stored V (Succ q) F).
Proof. eapply square;[exact (ArithmeticEnvironmentShiftPolynomial.bound G (ArithmeticHereditaryNormalSetup.syntax_bound N)
 (ArithmeticHereditaryNormalSetup.worker_bound N) (ArithmeticHereditaryNormalSetup.syntax_table N)
 (ArithmeticHereditaryNormalSetup.worker_table N) E F (ArithmeticHereditaryNormalSetup.original_model _ _ MN)
 (ArithmeticHereditaryNormalSetup.worker_model _ _ MN) SH)|exact HE]. Defined.
Definition term_shift G W R V q k t u (MR:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (SH:derives G (ArithmeticCheckerFacts.fact R (Succ W) Shift [k;t;u]))
 (HE:derives G (stored V q t)):derives G (stored V (Succ q) u).
Proof. exact (square G V q t u (ArithmeticShiftPolynomial.bound G W R t k u MR SH) HE). Defined.
Definition equal G V q t u (EQ:derives G (Eq t u)) (HE:derives G (stored V q t)):
 derives G (stored V q u).
Proof. eapply left_equality;[apply addition_left;exact EQ|exact HE]. Defined.
Definition start G m k E (BE:derives G (Le E m)):derives G (stored (val m) k E).
Proof. apply ArithmeticVariableListBounds.field_envelope;eapply transitive;[exact BE|apply ArithmeticFusedAtomicAppendBudget.sibling]. Defined.
Definition list_bound G m:derives G (Le (ArithmeticVariableListBounds.limit (val m)) (allowance m)).
Proof.
 eapply transitive with (t:=ArithmeticFusedRankOneResetReplay.largest (val m)).
 - apply ArithmeticCallBounds.forget_successor;exact (ArithmeticBinaryConstructors.first_bound G GExtend (ArithmeticVariableListBounds.limit (val m)) (val m)).
 - unfold allowance,ArithmeticFusedAtomicAppendBudget.budget,ArithmeticFusedRankOneResetReplay.width;ArithmeticFusedZeroSelection.pick.
Defined.
Definition bound G m k E (BK:derives G (Le k m)) (HE:derives G (stored (val m) k E)):
 derives G (Le E (allowance m)).
Proof. eapply transitive;[eapply ArithmeticVariableListBounds.code_bound;[eapply transitive;[exact BK|apply ArithmeticFusedAtomicAppendBudget.sibling]|exact HE]|apply list_bound]. Defined.
Definition step G m k E u (BK:derives G (Le (Succ k) m)) (HE:derives G (stored (val m) k E)) (HU:derives G (Le u (val m))):
 derives G (And (stored (val m) (Succ k) (binary GExtend E u)) (Le (binary GExtend E u) (allowance m))).
Proof. pose proof (extend _ (val m) k E u HE HU) as S;apply and_intro;[exact S|exact (bound _ m (Succ k) (binary GExtend E u) BK S)]. Defined.
End ArithmeticFusedClosureBudget.
Print Assumptions ArithmeticFusedClosureBudget.extend.
Print Assumptions ArithmeticFusedClosureBudget.bound.
Print Assumptions ArithmeticFusedClosureBudget.step.
Print Assumptions ArithmeticFusedClosureBudget.shift.
Print Assumptions ArithmeticFusedClosureBudget.term_shift.
