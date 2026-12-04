(** The extra bounded formula sees the sixteen request registers, the seven
    physical typing fields, and then the original ambient registers. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSymbolicVectorClock
 ArithmeticParallelPassObservation ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingViews.
From ManuscriptDeletionWalk Require Invariant.
From ManuscriptPassVariableDeletion Require Contexts.
From ManuscriptPassTelescope Require Survivors.
From ManuscriptPassDeleted Require SelectedLookup.
From ManuscriptPassSubstitution Require GradeSplice.
From ManuscriptPassLabels Require CertificateLabels.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation val:=ArithmeticFusedSymbolicVectorClock.value.
Local Abbreviation assign:=ArithmeticFusedSymbolicVectorClock.assignment.
Definition test R (p x w:env):=val 16 R (assign 7 p x)w.
Lemma test_ext R p x w p' x' w'
 (ep:forall i,p i=p' i)(ex:forall i,i<7->x i=x' i)(ew:forall i,i<16->w i=w' i):
 test R p x w=test R p' x' w'.
Proof. apply ArithmeticFusedSymbolicVectorClock.value_ext;[|exact ew].
 intro i;unfold assign;destruct(Nat.ltb i 7)eqn:b;[apply ex,Nat.ltb_lt,b|apply ep]. Qed.
Lemma test_sub R p x w f:subst_formula f(test R p x w)=
 test R(mapped(subst_term f)p)(mapped(subst_term f)x)(mapped(subst_term f)w).
Proof. unfold test;rewrite ArithmeticFusedSymbolicVectorClock.value_sub.
 apply ArithmeticFusedSymbolicVectorClock.value_ext;[intro i;unfold assign,ArithmeticParallelPassObservation.sub;
 destruct(Nat.ltb i 7)|];reflexivity. Qed.
Lemma test_ren R p x w f:rename_formula f(test R p x w)=
 test R(mapped(rn f)p)(mapped(rn f)x)(mapped(rn f)w).
Proof. unfold test;rewrite ArithmeticFusedSymbolicVectorClock.value_ren.
 apply ArithmeticFusedSymbolicVectorClock.value_ext;[intro i;unfold assign,ArithmeticParallelPassObservation.ren;
 destruct(Nat.ltb i 7)|];reflexivity. Qed.
Definition body R:=Imp R Invariant.body.
Definition schema R:=ArithmeticFusedSymbolicVectorClock.row 15(Var 32)(body R)Var Zero.
Definition goal R p x:=val 7(schema R)p x.
Lemma literal R p x w:val 16(body R)(assign 7 p x)w=
 Imp(test R p x w)(Invariant.point p x w).
Proof. change(Imp(test R p x w)(val 16 Invariant.body(assign 7 p x)w)=Imp(test R p x w)(Invariant.point p x w));
 rewrite Invariant.literal;reflexivity. Qed.
Lemma ordinary_bounded:bounded Invariant.body.
Proof.
 unfold Invariant.body,Invariant.point,Invariant.inputs,Invariant.request,Invariant.sizes,
 Invariant.frame,Contexts.context,Invariant.credit,Invariant.operand,Invariant.answer,Invariant.rows,CertificateLabels.paired.
 apply bounded_imp.
 - repeat first[solve[apply Survivors.small|apply SelectedLookup.small|apply fact_bounded|apply bounded_eq|apply bounded_le]|
   apply bounded_and|unfold GradeSplice.mapped;apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold GradeSplice.point|
   apply bounded_imp].
 - apply bounded_ex;repeat first[solve[apply fact_bounded]|apply bounded_and].
Qed.
Lemma small R (b:bounded R):bounded(schema R).
Proof. apply ArithmeticFusedSymbolicVectorClock.bounded_row,bounded_imp;[exact b|apply ordinary_bounded]. Qed.
Lemma as_row R p x:goal R p x=ArithmeticFusedSymbolicVectorClock.row 15(p 25)(body R)(assign 7 p x)Zero.
Proof. unfold goal,schema,val;rewrite ArithmeticFusedSymbolicVectorClock.row_sub;reflexivity. Qed.
Lemma goal_ren R p x f:rename_formula f(goal R p x)=goal R(mapped(rn f)p)(mapped(rn f)x).
Proof. apply ArithmeticFusedSymbolicVectorClock.value_ren. Qed.
Definition invoke G R p x w(I:derives G(goal R p x))(z:derives G(Eq(w 0)Zero))
 (fit:forall i,i<16->derives G(Le(w i)(p 25)))(guard:derives G(test R p x w))
 (req:derives G(Invariant.inputs p x w)):derives G(Invariant.answer p x w).
Proof. rewrite as_row in I;pose proof(ArithmeticFusedSymbolicVectorClock.use _ 15 _ _ _ _ w I z fit)as H.
 rewrite literal in H;exact(imp_elim _ _ _ (imp_elim _ _ _ H guard)req). Qed.
Lemma pack G R p x (use:forall J f(w:env),moves G J f->(forall i,i<16->derives J(Le(w i)(rn f(p 25))))->
 derives J(test R(mapped(rn f)p)(mapped(rn f)x)w)->
 derives J(Invariant.inputs(mapped(rn f)p)(mapped(rn f)x)w)->
 derives J(Invariant.answer(mapped(rn f)p)(mapped(rn f)x)w)):derives G(goal R p x).
Proof. rewrite as_row;apply ArithmeticFusedSymbolicVectorClock.intro;intros J f w mv fit z.
 rewrite <-(ArithmeticFusedSymbolicVectorClock.value_ext 16(body R)(assign 7(mapped(rn f)p)(mapped(rn f)x))w _ w).
 - rewrite literal;apply imp_intro,imp_intro;apply(use _ f w).
   + intros A h;apply under,under,mv,h.
   + intros;apply under,under,fit;assumption.
   + apply under,here.
   + apply here.
 - intro i;unfold assign,ArithmeticParallelPassObservation.ren;destruct(Nat.ltb i 7);reflexivity.
 - reflexivity.
Qed.
Print Assumptions invoke.
Print Assumptions pack.
