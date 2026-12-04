(** Literal input requests and output registers for each of the eleven
    clauses of the signed conversion checker. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticContextInsertionSyntax.
From ManuscriptArithmeticEquations Require EquationProgram EquationRows.
From ManuscriptArithmeticTyping Require TypingProgram TypingRows.
From ManuscriptPassPreservation Require EquationStorage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptSignedShift Require Export Gather RawBuild.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation E:=EquationProgram.instruction. Local Abbreviation rn:=rename_term.
Definition family r:=match r with EquationProgram.contract|EquationProgram.left _|EquationProgram.right _=>Step|_=>Signed end.
Definition inputs r (x:env) k:=let n:=x 0 in match r with
|EquationProgram.contract=>[scoped n k(x 1);scoped(Succ n)(Succ k)(x 2);scoped n k(x 3);scoped n k(x 4)]
|EquationProgram.left p=>[Job Step n(x 1)(x 2)(x 3)k;scoped(EquationProgram.inside p n)(EquationProgram.inside p k)(x 4)]
|EquationProgram.right p=>[scoped n k(x 1);Job Step(EquationProgram.inside p n)(x 2)(x 3)(x 4)(EquationProgram.inside p k)]
|EquationProgram.refl=>[scoped n k(x 1)]
|EquationProgram.reduce=>[Job Step n(x 1)(x 2)(x 3)k]
|EquationProgram.sym=>[Job Signed n(x 1)(x 2)(x 3)k]
|EquationProgram.trans=>[Job Signed n(x 1)(x 3)(x 4)k;Job Signed n(x 2)(x 4)(x 5)k]end.
Definition source r x k:=let xs:=EquationProgram.fields r x in
 Job(family r)(nth 0 xs Zero)(nth 1 xs Zero)(nth 2 xs Zero)(nth 3 xs Zero)k.
Definition target r n (w:nat->env)i:=nth i (Succ n::match r with
|EquationProgram.contract=>[w 0 1;w 1 1;w 2 1;w 3 1]
|EquationProgram.left _=>[w 0 0;w 0 1;w 0 2;w 1 1]
|EquationProgram.right _=>[w 0 1;w 1 0;w 1 1;w 1 2]
|EquationProgram.refl=>[w 0 1]
|EquationProgram.reduce|EquationProgram.sym=>[w 0 0;w 0 1;w 0 2]
|EquationProgram.trans=>[w 0 0;w 1 0;w 0 1;w 0 2;w 1 2]end)Zero.
Definition children G a js (w:nat->env):=forall i j,nth_error js i=Some j->derives G(point a j(w i)).
Definition regs_fit G V r (x:env):=forall j,j<EquationRows.arity r->derives G(Le(x j)V).
Definition heads_fit G V r x:=forall j,derives G(Le(nth j(EquationProgram.fields r x)Zero)V).
Ltac cases r:=destruct r;repeat match goal with p:EquationProgram.parent|-_=>destruct p end.
Lemma inputs_ren r x k f:map(act(rn f))(inputs r x k)=inputs r(mapped(rn f)x)(rn f k).
Proof. cases r;reflexivity. Qed.
Lemma source_ren r x k f:act(rn f)(source r x k)=source r(mapped(rn f)x)(rn f k).
Proof. cases r;unfold source,act;cbn[EquationProgram.fields nth Tickets.depth Tickets.key Tickets.left Tickets.right Tickets.cut Tickets.mode];
 rewrite ?ArithmeticBinaryConstructors.binary_rename,?ArithmeticArgumentPruning.unary_rename,?ArithmeticCallSyntax.pair_rename;
 repeat rewrite ArithmeticBinaryConstructors.binary_rename;repeat rewrite ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Lemma heads_move G V r x J f(m:TypingViews.moves G J f)(B:heads_fit G V r x):heads_fit J(rn f V)r(mapped(rn f)x).
Proof. intros i;pose proof(m _ (B i))as h;cbn[rename_formula] in h;
 rewrite <-ArithmeticArgumentPruning.nth_rename in h;cases r;cbn[EquationProgram.fields map]in *;
 repeat rewrite ?ArithmeticBinaryConstructors.binary_rename,?ArithmeticArgumentPruning.unary_rename,?ArithmeticCallSyntax.pair_rename in h;exact h. Qed.
Definition amounts G a r x k (w:nat->env):=forall i j,nth_error(inputs r x k)i=Some j->
 forall l,l<3->derives G(Le(w i l)(a 6)).
Lemma fund G a r x k (w:nat->env)(B:regs_fit G(a 0)r x)(F:derives G(setup a))(P:amounts G a r x k w):
 Workspace.small G(target r(x 0)w)(a 6).
Proof.
 cases r;intros [|[|[|[|[|[|i]]]]]];cbn[target nth];first[apply degree_room;[exact F|exact(B 0 ltac:(cbn;lia))]|
 match goal with |-derives _ (Le(w ?i ?l)_)=>exact(P i _ eq_refl l ltac:(lia)) end|apply zero|destruct i;apply zero].
Qed.
