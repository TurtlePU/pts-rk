(** Fixed-depth storage for a literal beta step. Only the compact donor
    enters the price of the signed key. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceSix Require SignedRows SignedApplication.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptUntaggedEquality Require SourceRoom BetaSites.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticRawSubstitutionModelSyntax ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation dummy:=TypingProgram.dummy.
Definition scope_bank:=it 256.
Definition limit:=it 1024.
Definition key b u:=unary EReduce(SignedRows.contraction dummy b u).
Lemma target G b:le G(ArithmeticRawSubstitutionModelSyntax.target(scope_bank b))(limit b).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound (ArithmeticRawSubstitutionModelSyntax.target(Var 0)) G
  (fun _=>scope_bank b)(scope_bank b)(fun _=>reflexive G _)) as fee.
 rewrite ArithmeticRawSubstitutionModelSyntax.target_subst in fee.
 eapply transitive;[exact fee|]. unfold scope_bank,limit;rewrite <-ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.height_monotone;abstract(vm_compute;lia).
Qed.
Lemma annotation G V b (fit:le G V b):le G(SignedApplication.base V dummy)(limit b).
Proof.
 change(SignedApplication.base V dummy)with(subst_term(fun _=>V)(SignedApplication.base(Var 0)dummy)).
 eapply transitive;[apply ArithmeticTermTowerBounds.expression_bound;intro;exact fit|].
 apply ArithmeticTermTowerBounds.height_monotone;abstract(vm_compute;lia).
Qed.
Lemma written G u s x (u0:le G u x)(s0:le G s x):le G(key s u)(limit x).
Proof.
 pose(a:=SignedRows.regs[s;u]).
 change(key s u)with(subst_term a(key(Var 0)(Var 1))).
 eapply transitive;[apply ArithmeticTermTowerBounds.expression_bound|apply ArithmeticTermTowerBounds.height_monotone;abstract(vm_compute;lia)].
 intros [|[|i]];first[exact u0|exact s0|destruct i;apply zero].
Qed.
Lemma beta G b n s u y (n0:le G n b)(s0:le G s b)(u0:le G u b)(y0:le G y b):
 le G(SignedRows.beta_cost n dummy s u y)(limit b).
Proof.
 eapply transitive;[exact(BetaSites.funded G b n s u y n0 s0 u0 y0)|].
 apply ArithmeticTermTowerBounds.height_monotone;lia.
Qed.
Print Assumptions target.
Print Assumptions written.
