(** Match the synthesized endpoints to the caller's actual original Shift
    rows. Only the new certificate remains existential, bounded by e squared. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticShiftFunctionality ArithmeticCallArguments ArithmeticFormulaActions.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptSignedShift Require Export Induction Schedule.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation sh:=shift_term.
Definition written V H b n e s t:=BEx(bound e)
 (raw(sh V)(sh H)(op(kind_of b))[Succ(sh n);Var 0;sh s;sh t]).
Lemma written_ren V H b n e s t f:rename_formula f(written V H b n e s t)=
 written(rn f V)(rn f H)b(rn f n)(rn f e)(rn f s)(rn f t).
Proof. unfold written,BEx,raw;cbn[rename_formula];rewrite fact_rename;cbn[map rename_term lift_rename];
 rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma put G V H b n e s t w (B:derives G(Le w(bound e)))(D:derives G(raw V H(op(kind_of b))[Succ n;w;s;t])):
 derives G(written V H b n e s t).
Proof. apply(ex_intro _ _ w);unfold inst,raw;cbn[subst_formula];rewrite fact_subst;
 cbn[map subst_term replace_zero];rewrite !instantiate_shift_term;apply and_intro;[exact B|exact D]. Qed.
Theorem shifted G a b n e s t k s' t' (F:derives G(setup a))(K:derives G(Le k n))
 (D:derives G(input a b n e s t))(sx:derives G(graph(a 6)(a 7)k s s'))(ty:derives G(graph(a 6)(a 7)k t t')):
 derives G(written(a 10)(a 11)b n e s' t').
Proof.
 eapply(Tickets.use _ _ _ _ (walk _ _ _ _ _ _ _ _ F D K));intros J f m w B P.
 rewrite written_ren;pose proof(m _ (shift_raw _ _ F))as M;rewrite model_rename in M.
 pose proof(m _ sx)as gs;pose proof(m _ ty)as gt;unfold graph,raw in gs,gt;rewrite fact_rename in gs,gt.
 assert(tag:mode(act(rn f)(Job(kind_of b)n e s t k))<>Scoped)by(destruct b;discriminate).
 apply(put _ _ _ _ _ _ _ _ (w 0));[exact(equation_size _ _ _ _ P tag)|].
 eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity| | |exact(eqrow _ _ _ _ P tag)].
 - exact(ArithmeticShiftFunctionality.shift_unique _ _ _ _ _ _ _ M(lhs _ _ _ _ P tag)gs).
 - exact(ArithmeticShiftFunctionality.shift_unique _ _ _ _ _ _ _ M(rhs _ _ _ _ P tag)gt).
Qed.
Theorem original G a b n e s t k s' t' (F:derives G(setup a))(K:derives G(Le k n))
 (D:derives G(input a b n e s t))(sx:derives G(graph(a 2)(a 3)k s s'))(ty:derives G(graph(a 2)(a 3)k t t')):
 derives G(written(a 10)(a 11)b n e s' t').
Proof.
 pose(le:=transitive _ _ _ _ (scope_larger _ _ F)(mid_shift _ _ F)).
 eapply shifted;[exact F|exact K|exact D| |];eapply(copy _ _ _ _ _ Shift _ le (source_raw _ _ F)(shift_raw _ _ F));assumption.
Qed.
Print Assumptions shifted.
Print Assumptions original.
