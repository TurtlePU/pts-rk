(** At each physical typing child the bounded induction hypothesis can be
    called at a new cutoff, new receiving telescopes and new shifted wires.
    The insertion and all six-rule and label tables are parameters. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticDigitSubstitution ArithmeticFusedSymbolicVectorClock ArithmeticParallelPassObservation.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptErasureShift Require Import Resources.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptOperandWeakening Require Result.
From ManuscriptOperandWalk Require Import WalkState.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation val:=ArithmeticFusedSymbolicVectorClock.value.
(** x = c,n,D,E,s,T,g. w = 0,k,F,L,h,s',h',T'. *)
Definition inputs p (x w:env):=And (frame p(x 1)(x 2)(x 3)(w 1)(w 2)(w 3))
 (And(CertificateLabels.row(p 12)(p 13)(x 0)(w 4))
 (And(graph(p 6)(p 7)(w 1)(x 4)(w 5))
 (And(graph(p 6)(p 7)(w 1)(w 4)(w 6))(graph(p 6)(p 7)(w 1)(x 5)(w 7))))).
Definition answer (p x w:env):=Result.proof_at(p 14)(p 15)(p 10)(p 11)(Succ(x 1))(w 2)(w 3)(x 0)(w 5)(w 6)(w 7)(x 6).
Definition point p x w:=Imp(inputs p x w)(answer p x w).
Definition body:=point(fun i=>Var(15+i))(fun i=>Var(8+i))Var.
Definition schema:=ArithmeticFusedSymbolicVectorClock.row 7 (Var 13) body Var Zero.
Definition goal p x:=val 7 schema p x.
Definition data k F L h u v A :env:=fun i=>nth i[Zero;k;F;L;h;u;v;A]Zero.
Lemma pair_sub V H T K n D E c u v A g s:subst_formula s(CertificateLabels.paired V H T K n D E c u v A g)=
 CertificateLabels.paired(st s V)(st s H)(st s T)(st s K)(st s n)(st s D)(st s E)(st s c)(st s u)(st s v)(st s A)(st s g).
Proof. unfold CertificateLabels.paired,CertificateLabels.row,typed;cbn[subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma result_sub V H T K n D E c u v A g s:subst_formula s(Result.proof_at V H T K n D E c u v A g)=
 Result.proof_at(st s V)(st s H)(st s T)(st s K)(st s n)(st s D)(st s E)(st s c)(st s u)(st s v)(st s A)(st s g).
Proof. unfold Result.proof_at,BEx;cbn[subst_formula];rewrite pair_sub;cbn[subst_term lift_subst];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma point_sub p x w f:subst_formula f(point p x w)=point(mapped(st f)p)(mapped(st f)x)(mapped(st f)w).
Proof. unfold point,inputs,answer,graph,raw,CertificateLabels.row;cbn[subst_formula];rewrite frame_sub,result_sub,!fact_subst;reflexivity. Qed.
Lemma literal p x w:val 8 body(ArithmeticFusedSymbolicVectorClock.assignment 7 p x)w=point p x w.
Proof. unfold val,body;rewrite point_sub;reflexivity. Qed.
Lemma small:bounded schema.
Proof. apply ArithmeticFusedSymbolicVectorClock.bounded_row;unfold body,point,inputs,answer.
 apply bounded_imp;[repeat first[solve[apply WalkState.small|apply fact_bounded]|apply bounded_and]|].
 apply bounded_ex,bounded_and;apply fact_bounded. Qed.
Lemma as_row p x:goal p x=ArithmeticFusedSymbolicVectorClock.row 7(p 6)body(ArithmeticFusedSymbolicVectorClock.assignment 7 p x)Zero.
Proof. unfold goal,schema,val;rewrite ArithmeticFusedSymbolicVectorClock.row_sub;reflexivity. Qed.
Definition read G p x w (I:derives G(goal p x))(zero:derives G(Eq(w 0)Zero))
 (fit:forall i,i<8->derives G(Le(w i)(p 6)))(P:derives G(inputs p x w)):derives G(answer p x w).
Proof. rewrite as_row in I;pose proof(ArithmeticFusedSymbolicVectorClock.use _ 7 _ _ _ _ w I zero fit)as H.
 rewrite literal in H;exact(imp_elim _ _ _ H P). Qed.
Lemma pack G p x (go:forall J f (w:env),moves G J f->(forall i,i<8->derives J(Le(w i)(rn f(p 6))))->
 derives J(inputs(mapped(rn f)p)(mapped(rn f)x)w)->derives J(answer(mapped(rn f)p)(mapped(rn f)x)w)):derives G(goal p x).
Proof. rewrite as_row;apply ArithmeticFusedSymbolicVectorClock.intro;intros J f w m fit z.
 rewrite <- (ArithmeticFusedSymbolicVectorClock.value_ext 8 body
 (ArithmeticFusedSymbolicVectorClock.assignment 7(mapped(rn f)p)(mapped(rn f)x))w _ w).
 - rewrite literal;apply imp_intro;apply(go _ f w);[intros A h;apply under,m,h|intros;apply under,fit;assumption|apply here].
 - intro i;unfold ArithmeticFusedSymbolicVectorClock.assignment,ArithmeticParallelPassObservation.ren;destruct (Nat.ltb i 7);reflexivity.
 - reflexivity.
Qed.
