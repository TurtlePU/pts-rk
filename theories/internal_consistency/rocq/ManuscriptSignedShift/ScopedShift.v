(** Produce a genuine shifted term and its new raw scope at the fixed
    shift table. In particular the contractum may be shifted from its
    reconstructed scope. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticShiftTotality ArithmeticShiftOutputScope
 ArithmeticShiftOutputSyntax ArithmeticSubstitutionScope ArithmeticShiftFunctionality ArithmeticCallArguments.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptSignedShift Require Export ShiftFrame.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Definition shifted G a n k t Z (F:derives G(setup a))(kn:derives G(Le k n))(sc:derives G(scope(a 4)(a 5)n t))
 (go:forall J f,TypingViews.moves G J f->forall u,
 derives J(graph(rn f(a 6))(rn f(a 7))(rn f k)(rn f t)u)->
 derives J(scope(rn f(a 6))(rn f(a 7))(Succ(rn f n))u)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose proof(ArithmeticShiftTotality.shift_total G (a 4)(a 5)(a 6)(a 7)n k t (scope_raw _ _ F)(shift_raw _ _ F)(shift_room _ _ F)kn sc)as witness.
 eapply ex_elim;[exact witness|].
 match goal with |-derives (?A::?J) _=>
 pose(m:=fun B(d:derives G B)=>under J A _ (renaming _ _ S d));pose(row:=and_right _ _ _(and_right _ _ _(here J A))) end.
 assert(M:derives _ (setup(RoundLogic.mapped(rn S)a)))by(rewrite <-setup_ren;exact(m _ F)).
 apply(go _ S m (Var 0)row).
 pose proof(m _ sc)as s;unfold scope,raw in s;rewrite fact_rename in s.
 exact(ArithmeticShiftOutputScope.output_scope _ _ _ _ _ _ _ _ _ (scope_raw _ _ M)(shift_raw _ _ M)(shift_room _ _ M)(m _ kn)s row).
Qed.
Lemma old_scope G a n t (F:derives G(setup a))(sc:derives G(scope(a 2)(a 3)n t)):
 derives G(scope(a 4)(a 5)n t).
Proof. eapply(copy _ (a 2)(a 3));[frame F|frame F|frame F|exact sc]. Qed.
Lemma contractum G a n b u y (F:derives G(setup a))(body:derives G(scope(a 2)(a 3)(Succ n)b))
 (arg:derives G(scope(a 2)(a 3)n u))(value:derives G(sub(a 2)(a 3)u b y)):derives G(scope(a 4)(a 5)n y).
Proof. eapply(ArithmeticSubstitutionScope.scope_substitute _ (a 2)(a 4)(a 3)(a 5)n Zero u b y);
 [frame F|frame F|frame F|apply zero|exact body|exact(old_scope _ _ _ _ F arg)|exact value]. Qed.
Print Assumptions shifted.
Print Assumptions contractum.
