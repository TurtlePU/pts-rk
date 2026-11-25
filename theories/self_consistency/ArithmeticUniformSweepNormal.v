(** The normal branch and actual-head discrimination in the graded pass. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticTreeDeductions ArithmeticCheckerFacts ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedNormalCap ArithmeticNormalReductionInvariant ArithmeticNormalizedFacts ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypedShiftLambda ArithmeticRankedSubstitutionResult ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticUniformSweepStep.
Module ArithmeticUniformSweepNormal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexCases.ArithmeticRankedRedexCases.
Local Abbreviation fs:=(nat->term).
Local Abbreviation one:=(Succ Zero).
Local Abbreviation rn:=rename_term.
Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation step:=ArithmeticUniformSweepStep.step.
Local Abbreviation normal:=ArithmeticNormalReductionInvariant.normal.
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Definition boolean G p d n t l g h (M:derives G (model_at p)) (O:derives G (entry p d n t l g h)):derives G (Or (Eq h Zero) (Eq h one)).
Proof. eapply (invert G p d n t l g h _ M O);intros K f v k s b ed en et el eg eh tests data;destruct k as [z|[]|z];first [apply or_left,symmetry;exact eh|apply or_right,symmetry;exact eh]. Qed.
Definition rigid_flag G p d n t l g h (M:derives G (model_at p)) (O:derives G (entry p d n t l g h)) (N:derives G (Not (lambda t))):derives G (Eq h Zero).
Proof.
 eapply (invert G p d n t l g h _ M O);intros K f v k s b ed en et el eg eh tests data;destruct k as [z|[]|z];try (apply symmetry;exact eh).
 pose proof (v _ N) as nn;unfold Not in nn;cbn [rename_formula] in nn;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in nn.
 apply false_elim;eapply imp_elim;[exact nn|eapply ArithmeticTypedShiftLambda.shape_equal;[exact et|apply ArithmeticTypedEnvironment.lambda_intro]].
Qed.
Definition lambda_flag G p d n a b l g h (M:derives G (model_at p)) (O:derives G (entry p d n (binary TLam a b) l g h)):derives G (Eq h one).
Proof.
 eapply (invert G p d n (binary TLam a b) l g h _ M O);intros K f v k s B ed en et el eg eh tests data;rewrite binary_rename in et;destruct k as [[]|[]|[]];first [apply symmetry;exact eh|apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et];discriminate].
Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let q:=fresh in pose proof (and_right _ _ _ H) as q;get q].
Theorem unchanged G p d n t l g h V R m T e (M:derives G (models p)) (N:derives G (ArithmeticNormalizedFacts.model V R m T e)) (RK:derives G (row p (Succ d) n t l g h)) (NF:derives G (normal T e n t)):derives G (step p d n t l g h t l h).
Proof.
 assert (rm:derives G (model_at (pars p))) by get M;pose proof (and_left _ _ _ RK) as r.
 apply and_intro;[apply and_intro;[eapply ArithmeticRankedNormalCap.lower;[exact rm|exact N|exact r|exact NF|apply successor_right,reflexive]|eapply and_right;exact RK]|apply and_intro;[apply and_intro;[exact (boolean G (pars p) _ _ _ _ _ _ rm r)|apply imp_intro,or_left,here]|apply ArithmeticUniformSweepStep.identity]].
Qed.
End ArithmeticUniformSweepNormal.
Print Assumptions ArithmeticUniformSweepNormal.unchanged.
Print Assumptions ArithmeticUniformSweepNormal.rigid_flag.
