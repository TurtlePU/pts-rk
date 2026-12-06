(** Install the transformed equation and its trace on identical proof bytes. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticPairSquaring ArithmeticCallBounds ArithmeticSourceModelWitnesses.
From ManuscriptPassCertificateCost Require Rewrite Double Nested TraceBuild.
From ManuscriptCertificateShells Require Constructors Shell.
From ManuscriptPassPreservation Require EquationStorage.
From ManuscriptArithmeticEquations Require EquationRows EquationProgram.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Payment.
From ManuscriptSignedSubstitution Require Export Answer.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation Q:=Double.ceiling.
Definition tag i:=kind(output i Var).
Definition component i (a:nat->term) j:=nth j(EquationProgram.fields i a)Zero.
Lemma limit G w:derives G(Le(Q(Double.score w w))(it 32 w)).
Proof. eapply transitive;[exact(ArithmeticTermTowerBounds.expression_bound(Q(Double.score(Var 0)(Var 0)))G(fun _=>w)w(fun _=>reflexive _ _))|
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia]. Qed.
Lemma raw_bound G e (F:derives G(setup e)):derives G(Le(e 6)(e 14)).
Proof. eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 256)|exact(get _ _ leaf_room F)]. Qed.
Lemma key_room G e d(F:derives G(setup e))(D:derives G(Le d(e 0))):derives G(Le d(Q(e 14))).
Proof. eapply transitive;[exact D|]. eapply transitive;[exact(get _ _ old_domain F)|].
 eapply transitive;[exact(raw_bound _ _ F)|apply(ArithmeticTermTowerBounds.increasing 2)]. Qed.
Lemma magnitude G e u (F:derives G(setup e))(D:derives G(Le u(e 6))):derives G(Le u(price e)).
Proof. eapply transitive;[exact D|]. eapply transitive;[apply raw_bound,F|apply ArithmeticTermTowerBounds.increasing]. Qed.
Lemma leaf G e d v(F:derives G(setup e))(D:derives G(Le d(e 0)))(V:derives G(Le v(e 14))):derives G(trace e d v).
Proof. pose(a:=fun i=>nth i[e 14;e 15;d;v]Zero).
 exact(and_left _ _ _ (TraceBuild.write G(e 14)(e 12)(e 13)Rewrite.payload a(e 14)(e 14)
 (get _ _ traces F)(get _ _ trace_space F)(limit _ _)ltac:(intros i xs h;destruct i;discriminate)V
 (ArithmeticTermTowerBounds.increasing 2 _ _)(transitive _ _ _ _(get _ _ operand_room F)(ArithmeticTermTowerBounds.increasing 2 _ _))(key_room _ _ _ F D))). Qed.
Theorem install G e i a b (F:derives G(setup e))(key:derives G(Le(component i a 1)(e 0)))
 (regs:Workspace.small G b(price e))(structural:Shell.ready G(e 12)(e 13)(e 14)(e 15)(Constructors.equation i a b(e 15)(e 15)))
 (child:derives G(EquationRows.rows(e 11)(Succ(e 10))(EquationProgram.child i b)))
 (src:derives G(EquationRows.rows(e 9)(Succ(e 8))(EquationProgram.syntax i b))):
 derives G(answer e(tag i)(b 0)(component i a 1)(component i b 2)(component i b 3)).
Proof. pose(q:=ArithmeticTermTowerBounds.increasing 2 G(e 14)).
 pose(op:=transitive _ _ _ _ (get _ _ operand_room F)q).
 pose(old:=key_room _ _ _ F key).
 pose(t:=Constructors.signed G(e 14)(e 12)(e 13)(e 14)(e 15)(e 14)(e 14)i a b(e 15)(e 15)
 (get _ _ traces F)(get _ _ trace_space F)(limit _ _)q op old structural).
 pose(size:=transitive _ _ _ _ (Nested.accepted G _ _ _ _ _ _ _ _(get _ _ traces F)t q op old)(limit _ _)).
 pose(row:=fst(EquationStorage.store G(e 10)(e 9)(Succ(e 8))(e 11)(price e)i b(get _ _ six F)regs(get _ _ signed_space F)child src)).
 eapply(put _ _ _ _ _ _ _ (component i b 1));[exact size|destruct i;exact row|exact t].
Qed.
Print Assumptions install.
