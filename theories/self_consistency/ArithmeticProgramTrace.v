(** Full arithmetic proof-table arithmetization for a finite arithmetic
    program. The predicate-only formula has one extra bound parameter. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticTraceSyntax ArithmeticTraceDeductions ArithmeticHornProofs
 ArithmeticTableDigits ArithmeticClauseFormula.
Import ListNotations.
Module ArithmeticProgramTrace.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticTraceSyntax.ArithmeticTraceSyntax
 ArithmeticTraceDeductions.ArithmeticTraceDeductions ArithmeticHornProofs.ArithmeticHornProofs
 ArithmeticTableDigits.ArithmeticTableDigits ArithmeticClauseFormula.ArithmeticClauseFormula.
Definition trace P x:=TEx(TEx(TEx(TAnd
 (TAll 0(TOr(TEq(Var 0)(Var 1))(program_formula P(Var 3)(Var 2)(Var 0))))
 (earlier(Var 2)(Var 1)(Var 0)(up3 x))))).
Theorem trace_tables P x e:holds e(functional(trace P x))<->
 exists T b n,rows P(digit T b)n /\ exists j,j<n /\ digit T b j=term_value e x.
Proof.
 unfold trace;cbn [functional holds BAll term_value shift_term rename_term extend];split.
 - intros[T[b[n[HR HX]]]];exists T,b,n;split.
   + intros i Hi;specialize(HR i ltac:(lia));destruct HR as[E|H];[lia|].
     apply program_formula_exact in H;exact H.
   + apply earlier_exact in HX;rewrite up3_value in HX;exact HX.
 - intros[T[b[n[HR HX]]]];exists T,b,n;split.
   + intros i Hi;destruct(Nat.eq_dec i n)as[->|HN];[left;reflexivity|right].
     apply program_formula_exact;cbn [term_value extend];apply HR;lia.
   + apply earlier_exact;rewrite up3_value;exact HX.
Qed.
Theorem trace_exact P x e:holds e(functional(trace P x))<->derived P(term_value e x).
Proof.
 rewrite trace_tables;split.
 - intros[T[b[n[HR[j[HJ E]]]]]];rewrite <-E;exact(rows_sound P(digit T b)n HR j HJ).
 - intro H;destruct(proj1(ledger_complete P)_ H)as[xs[HX HM]].
   destruct(pack_table xs)as[T[b HD]].
   exists T,b,(length xs);split.
   + pose proof(ledger_rows P xs HX)as HR;intros i Hi;rewrite HD by exact Hi.
     eapply step_mono;[|exact(HR i Hi)];intros y[j[HJ EJ]];exists j;split;[exact HJ|rewrite HD by lia;exact EJ].
   + apply In_nth with(d:=0)in HM as[j[HJ EJ]];exists j;split;[exact HJ|rewrite HD by exact HJ;exact EJ].
Qed.
Definition predicate_trace P x:=flatten 0 S(trace P x).
Definition trace_soundness P x:
 ElementaryArithmetic.ElementaryArithmetic.derives []
 (Imp(embed(predicate_trace P x))(shift_formula(functional(trace P x)))):=
 flatten_soundness(trace P x)0 S.
Theorem predicate_trace_exact P x e:
 (exists W,holds(extend W e)(embed(predicate_trace P x)))<->derived P(term_value e x).
Proof. unfold predicate_trace;rewrite flatten_standard_exact;apply trace_exact. Qed.
Theorem predicate_trace_bounded P x:bounded(embed(predicate_trace P x)).
Proof. apply predicate_bounded. Qed.
End ArithmeticProgramTrace.
Print Assumptions ArithmeticProgramTrace.trace_exact.
Print Assumptions ArithmeticProgramTrace.trace_soundness.
Print Assumptions ArithmeticProgramTrace.predicate_trace_exact.
