(** Strict original derivation steps for a literal lambda on a grade plateau.
    The body and its classifier share one predecessor table, at the same
    extended context. The parent classifier may be arbitrarily large. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedBlockMapping ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticCallSyntax
 ArithmeticBinaryConstructors ArithmeticRelativeHornCases ArithmeticRelativeArgumentPruning ArithmeticTypingInversion ArithmeticRelativeHornActions
 ArithmeticRelativeHornArguments ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingRowDescent ArithmeticSourceModelWitnesses
 ArithmeticFactTransport ArithmeticArgumentPruning.
Module ArithmeticGuardedPlateauSource.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation ext:=(binary GExtend). Local Abbreviation sort:=(unary TSort). Local Abbreviation lower:=ArithmeticTypingRowDescent.result.
Local Abbreviation carrier:=ArithmeticTypingRowDescent.carrier. Local Abbreviation pool:=ArithmeticTypingRowDescent.pool_limit.
Local Abbreviation mv0:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation state:=ArithmeticTypingRowDescent.state.
Definition code n D a t T:=query Typing [n;D;lam a t;T].
Lemma code_ren n D a t T f:rn f (code n D a t T)=code (rn f n) (rn f D) (rn f a) (rn f t) (rn f T).
Proof. unfold code,query;rewrite ArithmeticCallSyntax.invoke_rename;cbn [map];rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition rule O L n D a t T:=ArithmeticRelativeHornActions.program_at [typing_lambda] (normal_bound O) (syntax_table O)
 (Succ (syntax_bound O)) L (carrier O) (code n D a t T).
Definition common O k n D a t T:=exists_block 2 (pool O)
 (And (state (up_parameters 2 O) (up 2 k) (Var 1) (Var 0))
 (rule (up_parameters 2 O) (Var 0) (up 2 n) (up 2 D) (up 2 a) (up 2 t) (up 2 T))).
Definition descend G O k n D a t T (bound:derives G (Le (Succ k) (carrier O)))
 (fit:derives G (Le (Succ (code n D a t T)) (carrier O)))
 (row:derives G (lower false O (Succ k) (code n D a t T))):derives G (common O k n D a t T).
Proof.
 pose (prev:=ArithmeticTypingRowDescent.expose_row _ _ _ _ bound fit row).
 unfold common;eapply (ArithmeticBoundedBlockMapping.map_block 2 (pool O));[|exact prev].
 apply and_intro;[eapply and_left;apply here|].
 unfold rule. eapply ArithmeticRelativeArgumentPruning.prune;[exact (ArithmeticTypingInversion.typing_plan TLam)|reflexivity|].
 eapply ArithmeticRelativeHornCases.prune;[apply ArithmeticNormalizedFacts.selection|].
 match goal with |-derives (?F0::?J) _=>pose proof (and_right _ _ _ (here J F0)) as instance end.

 unfold up in instance;rewrite code_ren in instance;exact instance.
Defined.
Definition initial G O n D a t T (mo:derives G (conditions O))
 (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing O n D (lam a t) T)):
 derives G (common O (normal_bound O) n D a t T).
Proof.
 eapply descend;[apply reflexive|exact (and_left _ _ _ typed)|exact (ArithmeticTypingRowDescent.from_typing _ _ _ _ _ _ mo typed)].
Defined.
End ArithmeticGuardedPlateauSource.
Print Assumptions ArithmeticGuardedPlateauSource.descend.
Print Assumptions ArithmeticGuardedPlateauSource.initial.
