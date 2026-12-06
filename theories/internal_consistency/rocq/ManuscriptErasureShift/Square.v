(** Rebuild the missing edge of either stored erase_pi square, including the
    family in its actual reabstracted form. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticShiftTotality ArithmeticShiftScope ArithmeticShiftCommutation ArithmeticShiftOutputScope
 ArithmeticCallArguments ArithmeticSourceModelWitnesses ArithmeticSuccessorDeductions ArithmeticCallSyntax.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptErasureScope Require Templates.
From ManuscriptErasureShift Require Export Resources.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Lemma lift_scope G a n t s (F:derives G(funded a))(N:derives G(Le n(a 0)))(S:derives G(Le s(a 0)))
 (sc:derives G(scope(a 4)(a 5)n t))(lift:derives G(graph(a 2)(a 3)Zero t s)):derives G(scope(a 4)(a 5)(Succ n)s).
Proof.
 pose(p:=fun i=>nth i[n;s]Zero).
 assert(sm:Workspace.small G p(a 0))by(intros [|[|i]];first[exact N|exact S|destruct i;apply zero]).
 eapply(ArithmeticShiftScope.scope_shift _ _ _ _ _ _ _ (scope_raw _ _ (base _ _ F)) sc (old_mid _ _ _ _ F lift)).
 exact(Templates.head G _ _ p sm (and_left _ _ _ (and_right _ _ _ F)) (Succ(Var 0))(Var 1) ltac:(vm_compute;lia)).
Qed.
Lemma family_scope G a n b(F:derives G(funded a))(N:derives G(Le n(a 0)))(B:derives G(Le b(a 0)))
 (body:derives G(scope(a 4)(a 5)(Succ n)b)):derives G(scope(a 4)(a 5)n(TypingProgram.lam TypingProgram.dummy b)).
Proof.
 pose(p:=fun i=>nth i[n;b]Zero).
 assert(sm:Workspace.small G p(a 0))by(intros [|[|i]];first[exact N|exact B|destruct i;apply zero]).
 pose(r:=scope_raw _ _ (base _ _ F));pose(room:=and_left _ _ _ (and_right _ _ _ F)).
 eapply(Templates.sc_lam G _ _ _ p r sm room (Var 0) TypingProgram.dummy(Var 1));[vm_compute;lia| |exact body].
 eapply(Templates.sc_leaf G _ _ _ p r sm room _ false);[vm_compute;lia|exact(digit _ _ 2 F ltac:(vm_compute;lia))|apply eq_reflexivity].
Qed.
Theorem complete G a n k t s u v (F:derives G(funded a))(K:derives G(Le k n))
 (sc:derives G(scope(a 4)(a 5)n t))(old:derives G(graph(a 2)(a 3)Zero t s))
 (insertion:derives G(graph(a 6)(a 7)k t u))(lifted:derives G(graph(a 6)(a 7)(Succ k)s v)):
 derives G(graph(a 8)(a 9)Zero u v).
Proof.
 pose(B:=base _ _ F).
 pose(su:=ArithmeticShiftOutputScope.output_scope _ _ _ _ _ _ _ _ _ (scope_raw _ _ B)(shift_raw _ _ B)(shift_room _ _ B)K sc insertion).
 pose(M:=target_raw _ _ B);pose(o:=old_end _ _ _ _ F old);pose(h:=to_end _ _ _ _ F insertion);pose(l:=to_end _ _ _ _ F lifted).
 eapply ex_elim;[exact(ArithmeticShiftTotality.shift_total _ _ _ _ _ (Succ n)Zero u (shift_raw _ _ B)M ltac:(funds F)(zero _ _)su)|].
 match goal with |-derives (?A::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(edge:=and_right _ _ _(and_right _ _ _(here J A)))end.
 unfold shift_formula,graph,raw;rewrite fact_rename;cbn [map rename_term].
 eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|apply eq_reflexivity| |exact edge].
 pose proof(m _ M)as mm;rewrite model_rename in mm.
 pose proof(m _ h)as hh;pose proof(m _ l)as ll;pose proof(m _ o)as oo;unfold raw in hh,ll,oo;rewrite fact_rename in hh,ll,oo.
 exact(ArithmeticShiftCommutation.shift_commute _ _ _ (rn S k)Zero(rn S t)(rn S u)(rn S s)(Var 0)(rn S v)mm (zero _ _)hh edge oo ll).
Qed.
Print Assumptions complete.
