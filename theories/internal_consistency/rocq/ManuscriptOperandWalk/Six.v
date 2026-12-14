(** Uniform weakening of all six constructors through one simultaneous
    type-and-grade insertion. The retained depth is an EA term. *)
From Stdlib Require Import List.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptErasureShift Require Import Resources.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptOperandWeakening Require Result.
From ManuscriptOperandWalk Require Import WalkCalls.
From ManuscriptOperandWalk Require VariableConversion Formation Product Lambda Application.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Lemma rules:dispatch.
Proof.
 intros k hk;destruct k;cbn in hk;try solve[exfalso;intuition discriminate].
 - exact Formation.sort_case.
 - exact VariableConversion.variable.
 - exact Product.formation.
 - exact Lambda.abstraction.
 - exact ManuscriptOperandWalk.Application.elimination.
 - exact VariableConversion.conversion.
Qed.
Theorem insert G p n D E c s h A g k F L u v U
 (ready:support G p)(path:derives G(frame p n D E k F L))
 (input:derives G(CertificateLabels.paired(p 12)(p 13)(p 0)(p 1)n D E c s h A g))
 (ds:derives G(graph(p 6)(p 7)k s u))(dh:derives G(graph(p 6)(p 7)k h v))(dt:derives G(graph(p 6)(p 7)k A U)):
 derives G(Result.proof_at(p 14)(p 15)(p 10)(p 11)(Succ n)F L c u v U g).
Proof.
 pose(x:=fun i=>nth i[c;n;D;E;s;A;g]Zero).
 pose(t:=and_left _ _ _ input).
 pose(all:=WalkInduction.run rules G p x ready t).
 exact(WalkCalls.invoke G p x k F L h u v U ready all(Workspace.field _ _ _ _ _ 0 t)path(and_right _ _ _ input)ds dh dt).
Qed.
Print Assumptions insert.
