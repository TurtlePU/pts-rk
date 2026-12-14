(** An eight-witness bank in EA, on the literal open application and
    certificate consumed by round propagation. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticTermTowerBounds ArithmeticEquality ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTypedSourceApplicationRules
 ArithmeticFiniteSetActions ArithmeticClauseFormula ArithmeticFormulaActions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Bank.
From ManuscriptArithmeticTyping Require TypingProgram GradeInduction HeadFacts TypingViews.
From ManuscriptProbeEntry Require ProbeRaw ProbeApplication.
From ManuscriptProbeTelescope Require ClosedProbe ProbeSetup ProbeAllocation.
From ManuscriptProbeSeed Require Seed SeedAllocation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition budget z:=it 1290 z.
Definition params c0 i:=nth i [Succ Zero;HeadFacts.probe_types;HeadFacts.probe_grades;ProbeRaw.fresh;Zero;c0]Zero.
Definition term t:=TypingProgram.ap t ProbeRaw.fresh.
Definition proof:=ProbeApplication.certificate.
Definition bank X P T B J i:=nth i [X;P;X;T;X;J;X;B]Zero.
Definition state (a:env) q t u c0:=And(Bank.models a)(And(Bank.evidence(params c0)a q t u c0)
 (And(fact(a 1)(Succ(a 0))Scope[Succ Zero;t])(fact(a 1)(Succ(a 0))Scope[Succ Zero;u]))).
Definition matrix:=state Var(Var 8)(Var 9)(Var 10)(Var 11).
Definition packet b c s h c0:=locals 8 b matrix [proof c s;term s;term h;c0](fun _=>Zero).
Lemma matrix_at a e q t u c0:RoundLogic.call matrix(front 8 a++[q;t;u;c0])e=state a q t u c0.
Proof. unfold matrix,state,RoundLogic.call;cbn [subst_formula];rewrite Bank.models_sub,Bank.evidence_sub,!fact_subst;reflexivity. Qed.
Lemma small b c s h c0:bounded(packet b c s h c0).
Proof. apply locals_bounded,bounded_and;[apply Bank.models_small|apply bounded_and;[apply Bank.evidence_small|apply bounded_and;apply fact_bounded]]. Qed.
Lemma term_ren t f:rn f(term t)=term(rn f t).
Proof. unfold term,TypingProgram.ap;rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma proof_ren c s f:rn f(proof c s)=proof(rn f c)(rn f s).
Proof. unfold proof,ProbeApplication.certificate,TypingProgram.node;rewrite ArithmeticArgumentPruning.unary_rename,
 ArithmeticTypedSourceApplicationRules.codes_rename;reflexivity. Qed.
Lemma packet_ren b c s h c0 f:rename_formula f(packet b c s h c0)=
 packet(rn f b)(rn f c)(rn f s)(rn f h)(rn f c0).
Proof. unfold packet;rewrite locals_ren;cbn [map];rewrite proof_ren,!term_ren;reflexivity. Qed.
Lemma pack G b a c s h c0 (B:Bank.small G a b)(S:derives G(state a(proof c s)(term s)(term h)c0)):
 derives G(packet b c s h c0).
Proof. eapply(introduce _ _ _ _ _ _ a);[exact B|rewrite matrix_at;exact S]. Qed.
Theorem use G b c s h c0 Z (D:derives G(packet b c s h c0))
 (go:forall J f,TypingViews.moves G J f->forall a,Bank.small J a(rn f b)->
 derives J(state a(proof(rn f c)(rn f s))(term(rn f s))(term(rn f h))(rn f c0))->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(eliminate _ _ _ _ _ _ _ D);intros J f m a B R.
 cbn [map] in R;rewrite matrix_at,proof_ren,!term_ren in R;exact(go _ _ m _ B R).
Qed.
Lemma reserve G z W (B:derives G(Le W z)):derives G(Le(ProbeSetup.reserve z W)(budget z)).
Proof. change(derives G(Le(it 1288(Add z W))(it 1288(it 2 z)))).
 apply ArithmeticTermTowerBounds.monotone,ArithmeticTermTowerBounds.sum_bound;[apply reflexive|exact B]. Qed.
Lemma within_stage G z:derives G(Le(budget z)(it 2048 z)).
Proof. apply ArithmeticTermTowerBounds.height_monotone;lia. Qed.
Print Assumptions use.
Print Assumptions small.
Print Assumptions within_stage.
