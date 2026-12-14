(** The actual beta/outer-cut square supplies a physical Context witness.
    Its entire three-field contraction certificate fits the raw leaf allowance. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds.
From ManuscriptPassOutputs Require CutBeta.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptObservationCost Require Payment.
From ManuscriptSignedSubstitution Require Export Logical.
From ManuscriptSignedSubstitution Require BetaResult.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation act:=RoundLogic.mapped.
Lemma original_to_cuts G e op xs(F:derives G(setup e))(D:derives G(fact(e 3)(Succ(e 2))op xs)):derives G(fact(e 7)(Succ(e 6))op xs).
Proof. pose(M:=get _ _ old F). eapply into_cuts;[exact F|].
 exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (and_left _ _ _(and_right _ _ _(and_right _ _ _ M)))
 (and_left _ _ _ M)(donor _ _ F)D). Qed.
Theorem beta:branch EquationProgram.contract.
Proof. intros G e a n k z x y D E A L R;pose(F:=funded D).
 pose(s:=and_left _ _ _(scopes _ _ _ F(top D))).
 pose(os:=into_cuts _ _ _ _ F(depth_eq _ _ _ _ _ _ E s)).
 pose(red:=original_to_cuts _ _ _ _ F(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(syntax D)))))).
 assert(fee:derives G(Le(Workspace.price(e 6))(e 10))).
 { eapply transitive;[exact(get _ _ leaf_room F)|]. eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 32)|].
   eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 256)|exact(get _ _ signed_space F)]. }
 pose(p:=CutBeta.root G(e 6)(e 7)(e 8)(e 9)(e 10)(e 11)n k z(a 1)(a 2)(a 3)(a 4)x y
  (get _ _ cuts F)(get _ _ receiver F)(get _ _ six F)(and_left _ _ _ A)(into_cuts _ _ _ _ F(and_left _ _ _(and_right _ _ _ A)))
  os red L R(get _ _ beta_space F)fee).
 exact(BetaResult.seal G e n(component EquationProgram.contract a 1)x y F(old_key _ _ _ _ D)p).
Qed.
Print Assumptions beta.
