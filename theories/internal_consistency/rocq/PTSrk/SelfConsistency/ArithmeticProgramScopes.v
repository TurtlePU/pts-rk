(** Every clause-local variable is bound in the generated arithmetic trace. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticTraceSyntax
 ArithmeticTableDigits ArithmeticHornProofs ArithmeticClauseFormula ArithmeticProgramTrace ArithmeticFormulaScopes.
Import ListNotations.
Module ArithmeticProgramScopes.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticTraceSyntax.ArithmeticTraceSyntax
 ArithmeticTableDigits.ArithmeticTableDigits ArithmeticHornProofs.ArithmeticHornProofs
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticProgramTrace.ArithmeticProgramTrace
 ArithmeticFormulaScopes.ArithmeticFormulaScopes.
Lemma up_scope n k t:term_bound t<=n->term_bound(up k t)<=k+n.
Proof. intro H;eapply term_rename_scope;[exact H|intros;lia]. Qed.
Lemma up3_scope n t:term_bound t<=n->term_bound(up3 t)<=3+n.
Proof. intro H;eapply term_rename_scope;[exact H|intros;lia]. Qed.
Lemma digit_scope n T b i x:term_bound T<=n->term_bound b<=n->term_bound i<=n->term_bound x<=n->
 trace_scope n(digit_formula T b i x).
Proof.
 intros HT HB HI HX;pose proof(up3_scope n T HT);pose proof(up3_scope n b HB);
 pose proof(up3_scope n i HI);pose proof(up3_scope n x HX).
 unfold digit_formula;cbn [trace_scope term_bound];lia.
Qed.
Lemma earlier_scope n T b i t:term_bound T<=n->term_bound b<=n->term_bound i<=n->term_bound t<=n->
 trace_scope n(earlier T b i t).
Proof.
 intros HT HB HI HX;unfold earlier;cbn [trace_scope];split.
 - pose proof(term_shift_scope n i HI);cbn [term_bound];lia.
 - apply digit_scope;try(apply term_shift_scope;assumption);cbn [term_bound];lia.
Qed.
Lemma conjunction_scope n xs:Forall(trace_scope n)xs->trace_scope n(conjunction xs).
Proof. intro H;induction H;cbn [conjunction trace_scope term_bound];[lia|split;assumption]. Qed.
Lemma exists_n_scope k:forall n A,trace_scope(k+n)A->trace_scope n(exists_n k A).
Proof.
 induction k;intros n A H;cbn [exists_n];[exact H|apply IHk;cbn [trace_scope];replace(S(k+n))with(k+S n)in H by lia;exact H].
Qed.
Lemma clause_scope c n T b i:term_bound T<=n->term_bound b<=n->term_bound i<=n->
 trace_scope n(clause_formula c T b i).
Proof.
 intros HT HB HI;unfold clause_formula;apply exists_n_scope;unfold clause_body;cbn [trace_scope];split.
 - apply digit_scope;try(apply up_scope;assumption);unfold local_count;lia.
 - split;apply conjunction_scope,Forall_forall;intros A HA;apply in_map_iff in HA as[g[<- HG]].
   + pose proof(maximum_member _ constraint_bound(guards c)g HG)as H;
     destruct g;cbn [constraint_formula trace_scope constraint_bound]in *;unfold local_count;lia.
   + apply earlier_scope;try(apply up_scope;assumption).
     pose proof(maximum_member _ term_bound(premises c)g HG);unfold local_count;lia.
Qed.
Lemma program_scope P n T b i:term_bound T<=n->term_bound b<=n->term_bound i<=n->
 trace_scope n(program_formula P T b i).
Proof. intros HT HB HI;induction P;cbn [program_formula trace_scope];[exact I|split;[apply clause_scope;assumption|exact IHP]]. Qed.
Theorem trace_scope_bound P n x:term_bound x<=n->trace_scope n(trace P x).
Proof.
 intro H;unfold trace;cbn [trace_scope];split.
 - split;[lia|];split;[cbn [term_bound];lia|apply program_scope;cbn [term_bound];lia].
 - apply earlier_scope;cbn [term_bound];try lia;apply up3_scope,H.
Qed.
Theorem predicate_trace_scope P n x:term_bound x<=n->predicate_scope(S n)(predicate_trace P x).
Proof. intro H;apply flatten_scope with(k:=n);[apply trace_scope_bound,H|lia|intros;lia]. Qed.
End ArithmeticProgramScopes.
Print Assumptions ArithmeticProgramScopes.predicate_trace_scope.
