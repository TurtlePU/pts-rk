(** A residual path is counted in the original head steps. Its end is
    related by one superdevelopment to the original endpoint. All states
    range over the same source head graph and residual development graph. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHeadPathProgram ArithmeticWorkerBodyParallelProgram ArithmeticStandardBounds ArithmeticParallelPassObservation
 ArithmeticFusedSymbolicVectorClock ArithmeticFusedZeroFrameWitnesses ArithmeticSourceModelWitnesses ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticAdditionCancellation ArithmeticDigitBounds.
Module ArithmeticGuardedHeadStripSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation sub:=ArithmeticParallelPassObservation.sub.
Local Abbreviation hp:=ArithmeticHeadPathProgram.fact. Local Abbreviation dev:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation vc:=ArithmeticFusedSymbolicVectorClock.value.
Definition box (p:nat->term):=Add (p 0)(p 2).
Definition endrow (p:nat->term) n u x k i y:=And (Le i k)(And (dev (p 2)(p 3)n u y)(hp (p 4)(p 5)n x i y)).
Definition result p n u x k:=exists_block 2 (box p)(endrow (fun j=>up 2 (p j))(up 2 n)(up 2 u)(up 2 x)(up 2 k)(Var 1)(Var 0)).
Lemma end_ren p n u x k i y f:rename_formula f (endrow p n u x k i y)=endrow (ren f p)(rn f n)(rn f u)(rn f x)(rn f k)(rn f i)(rn f y).
Proof. unfold endrow;cbn [rename_formula];rewrite ArithmeticWorkerBodyParallelProgram.pass_rename,ArithmeticHeadPathProgram.fact_rename;reflexivity. Qed.
Lemma end_sub p n u x k i y f:subst_formula f (endrow p n u x k i y)=endrow (sub f p)(subst_term f n)(subst_term f u)(subst_term f x)(subst_term f k)(subst_term f i)(subst_term f y).
Proof. unfold endrow;cbn [subst_formula];rewrite ArithmeticWorkerBodyParallelProgram.pass_subst,ArithmeticHeadPathProgram.fact_subst;reflexivity. Qed.
Lemma result_ren p n u x k f:rename_formula f (result p n u x k)=result (ren f p)(rn f n)(rn f u)(rn f x)(rn f k).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,end_ren,!ArithmeticBoundedClauseSyntax.up_rename;unfold endrow,ren;rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma result_sub p n u x k f:subst_formula f (result p n u x k)=result (sub f p)(subst_term f n)(subst_term f u)(subst_term f x)(subst_term f k).
Proof. unfold result;rewrite ArithmeticGroundHornSyntax.block_subst,end_sub,!ArithmeticGroundHornSyntax.lifted_up;unfold endrow,sub,ren;rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Definition test (p s:nat->term):=Imp (hp (p 0)(p 1)(s 1)(s 2)(s 0)(s 3))(Imp (dev (p 2)(p 3)(s 1)(s 2)(s 4))(result p (s 1)(s 3)(s 4)(s 0))).
Definition template:=test (fun i=>Var(5+i))Var.
Definition level p:=ArithmeticFusedSymbolicVectorClock.row 4 (box p) template p.
Lemma value p s:vc 5 template p s=test p s.
Proof. unfold template,vc,test;cbn [subst_formula];rewrite ArithmeticHeadPathProgram.fact_subst,ArithmeticWorkerBodyParallelProgram.pass_subst,result_sub;reflexivity. Qed.
Lemma bounded_template:bounded template.
Proof. unfold template,test,result,endrow;repeat first [apply bounded_imp|apply ArithmeticHeadPathProgram.fact_bounded|apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticBoundedQuantifierBlocks.exists_bounded|constructor]. Qed.
Definition slots k n t u x (i:nat):=nth i [k;n;t;u;x] Zero.
Definition fit G (p:nat->term) n t k u x (h:derives G (hp (p 0)(p 1)n t k u))(d:derives G (dev (p 2)(p 3)n t x)):
 forall i,i<5->derives G (Le (slots k n t u x i)(box p)).
Proof.
 assert (s:forall i,derives G (Le (nth i [n;t;k;u] Zero)(box p))) by (intro i;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ _ i h)|apply ArithmeticAdditionCancellation.extend_right]).
 intros [|[|[|[|[|j]]]]] lim;unfold slots;cbn [nth];try lia;first [exact (s 0)|exact (s 1)|exact (s 2)|exact (s 3)|idtac].
 eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ _ 2 d)|apply ArithmeticDigitBounds.extend_left].
Qed.
Definition use G p n t k u x (all:derives G (level p k))(h:derives G (hp (p 0)(p 1)n t k u))(d:derives G (dev (p 2)(p 3)n t x)):derives G (result p n u x k).
Proof.
 pose proof (ArithmeticFusedSymbolicVectorClock.use G 4 (box p) template p k (slots k n t u x) all (eq_reflexivity _ _) (fit _ _ _ _ _ _ _ h d)) as ih.
 rewrite value in ih;exact (imp_elim _ _ _ (imp_elim _ _ _ ih h) d).
Qed.
Definition pack G p n u x k i y (cap:derives G (Le k (p 0)))(cost:derives G (Le i k))(d:derives G (dev (p 2)(p 3)n u y))(h:derives G (hp (p 4)(p 5)n x i y)):derives G (result p n u x k).
Proof.
 pose (s:=fun j:nat=>match j with 0=>y|_=>i end).
 unfold result;eapply (ArithmeticWitnessAssignments.witnesses G 2 _ _ s).
 - intros [|[|j]] e;unfold s,box;try lia.
   + eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ _ 2 d)|apply ArithmeticDigitBounds.extend_left].
   + eapply transitive;[exact cost|eapply transitive;[exact cap|apply ArithmeticAdditionCancellation.extend_right]].
 - rewrite end_sub,!ArithmeticLocalAssignments.assign_up;unfold endrow,sub,ren;rewrite !ArithmeticLocalAssignments.assign_up;repeat first [exact cost|exact d|exact h|apply and_intro].
Qed.
Definition open_result G p n u x k Z (r:derives G (result p n u x k))(go:forall J f,mv G J f->forall i y,derives J (endrow (ren f p)(rn f n)(rn f u)(rn f x)(rn f k)i y)->derives J (rename_formula f Z)):derives G Z.
Proof. eapply eliminate;[|exact r];unfold ArithmeticQuantifierBlocks.raise;eapply (go _ _ (ArithmeticSourceModelWitnesses.under_block 2 G (box p) _) (Var 1)(Var 0));apply here. Qed.
End ArithmeticGuardedHeadStripSyntax.
Print Assumptions ArithmeticGuardedHeadStripSyntax.use.
