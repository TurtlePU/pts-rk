(** A single bounded hypothesis at each physical six-rule child. The active
    operand proof belongs to the shortened telescope. The result uses one
    proof number in Rule, labels, and the structural rewrite table. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticSubstitutionComposition ArithmeticEquality ArithmeticDigitSubstitution ArithmeticParallelPassObservation ArithmeticFusedSymbolicVectorClock
 ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticTermTowerBounds ArithmeticPairSquaring.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptPassVariableDeletion Require Contexts.
From ManuscriptPassTelescope Require Survivors LookupBanks.
From ManuscriptPassDeleted Require SelectedLookup.
From ManuscriptPassSubstitution Require GradeSplice.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassCertificateCost Require Rewrite Double.
From ManuscriptOperandWeakening Require Result.
From ManuscriptOperandWalk Require WalkGoal.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation st:=subst_term. Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation value:=ArithmeticFusedSymbolicVectorClock.value.
(** p begins with the four registers of TypingInduction and the ten remaining
    raw lookup registers. Then receiving six and labels, old labels, payload
    bound B, workspace W, write bound, trace width/table, and universal bound. *)
Definition bank(p:env)i:=match i with 0=>p 3|1=>p 2|_=>p(i+2) end.
(** x = c,original depth,C,E,s,T,g.  w = 0,n,k,D,F,u,v,A,i,z,
    old label,substituted subject/label/type,d,h. *)
Definition frame(p x w:env):=Contexts.context(bank p)(p 14)(p 15)(p 22)(w 1)(w 2)
 (x 2)(w 3)(x 3)(w 4)(w 5)(w 7)(w 8).
Definition cut(p w:env) z t y:=LookupBanks.rows(bank p)10 Substitute[w 2;z;t;y].
Definition operand(p w:env):=CertificateLabels.paired(p 16)(p 17)(p 14)(p 15)(w 1)(w 3)(w 4)(w 9)(w 5)(w 6)(w 7)(w 8).
Definition credit(p x w:env):=And(Le(p 20)(Q(w 14)))(And(Le(w 9)(Q(w 14)))
 (And(Le(x 0)(Q(w 15)))(Le(Q(Double.score(w 14)(w 15)))(it 32(p 21))))).
Definition sizes(p x w:env):=And(Le(x 6)(p 22))(And(Le(w 11)(p 20))(And(Le(w 12)(p 20))(Le(w 13)(p 20)))).
Definition request(p x w:env):=And(sizes p x w)(And(Eq(x 1)(Succ(w 1)))(And(Le(w 2)(w 1))
 (And(frame p x w)(And(operand p w)(And(CertificateLabels.row(p 18)(p 19)(x 0)(w 10))
 (And(cut p w(w 5)(x 4)(w 11))(And(cut p w(w 6)(w 10)(w 12))
 (cut p w(w 5)(x 5)(w 13))))))))).
Definition inputs(p x w:env):=And(request p x w)(credit p x w).
Definition rows(p x w:env) q:=And
 (CertificateLabels.paired(p 16)(p 17)(p 14)(p 15)(w 1)(w 3)(w 4)q(w 11)(w 12)(w 13)(x 6))
 (Rewrite.row(p 23)(p 24)(p 20)(w 9)(x 0)q).
Definition answer(p x w:env):=BEx(p 14)(rows(mapped shift_term p)(mapped shift_term x)(mapped shift_term w)(Var 0)).
Definition point p x w:=Imp(inputs p x w)(answer p x w).
Definition body:=point(fun i=>Var(23+i))(fun i=>Var(16+i))Var.
Definition schema:=ArithmeticFusedSymbolicVectorClock.row 15(Var 32)body Var Zero.
Definition goal p x:=value 7 schema p x.
Lemma frame_sub p x w f:subst_formula f(frame p x w)=frame(mapped(st f)p)(mapped(st f)x)(mapped(st f)w).
Proof.
 unfold frame,Contexts.context,VariablePremises.wf;cbn[subst_formula];rewrite fact_subst.
 unfold Survivors.mapped,SelectedLookup.invariant,GradeSplice.mapped.
 rewrite !ArithmeticUniversalBlocks.block_subst,Survivors.point_sub,SelectedLookup.point_sub,GradeSplice.point_sub,
 !ArithmeticGroundHornSyntax.lifted_up.
 unfold Survivors.point,Survivors.map_env,LookupBanks.rows;rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity.
Qed.
Lemma request_sub p x w f:subst_formula f(request p x w)=request(mapped(st f)p)(mapped(st f)x)(mapped(st f)w).
Proof. unfold request,sizes,operand,cut,LookupBanks.rows,CertificateLabels.row;cbn[subst_formula].
 rewrite frame_sub,WalkGoal.pair_sub,!fact_subst;reflexivity. Qed.
Lemma request_ren p x w f:rename_formula f(request p x w)=request(mapped(rn f)p)(mapped(rn f)x)(mapped(rn f)w).
Proof. unfold request,sizes,frame,Contexts.context,operand,cut,VariablePremises.wf,LookupBanks.rows,CertificateLabels.row;
 cbn[rename_formula];rewrite Survivors.mapped_ren,SelectedLookup.invariant_ren,GradeSplice.mapped_ren,
 Result.pair_ren,!fact_rename;reflexivity. Qed.
Lemma rows_sub p x w q f:subst_formula f(rows p x w q)=rows(mapped(st f)p)(mapped(st f)x)(mapped(st f)w)(st f q).
Proof. unfold rows,Rewrite.row;cbn[subst_formula];rewrite WalkGoal.pair_sub,fact_subst;reflexivity. Qed.
Lemma answer_sub p x w f:subst_formula f(answer p x w)=answer(mapped(st f)p)(mapped(st f)x)(mapped(st f)w).
Proof. unfold answer,BEx;cbn[subst_formula];rewrite rows_sub;unfold rows,mapped;rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma point_sub p x w f:subst_formula f(point p x w)=point(mapped(st f)p)(mapped(st f)x)(mapped(st f)w).
Proof. unfold point,inputs,request,sizes,operand,credit,cut,LookupBanks.rows,CertificateLabels.row;cbn[subst_formula].
 rewrite frame_sub,WalkGoal.pair_sub,answer_sub,!fact_subst,ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma literal p x w:value 16 body(ArithmeticFusedSymbolicVectorClock.assignment 7 p x)w=point p x w.
Proof. unfold value,body;rewrite point_sub;reflexivity. Qed.
Lemma small:bounded schema.
Proof. apply ArithmeticFusedSymbolicVectorClock.bounded_row.
 unfold body,point,inputs,request,sizes,frame,Contexts.context,credit,operand,answer,rows,CertificateLabels.paired.
 apply bounded_imp.
 - repeat first[solve[apply Survivors.small|apply SelectedLookup.small|apply fact_bounded|apply bounded_eq|apply bounded_le]|
   apply bounded_and|unfold GradeSplice.mapped;apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold GradeSplice.point|
   apply bounded_imp].
 - apply bounded_ex;repeat first[solve[apply fact_bounded]|apply bounded_and].
Qed.
Lemma as_row p x:goal p x=ArithmeticFusedSymbolicVectorClock.row 15(p 25)body(ArithmeticFusedSymbolicVectorClock.assignment 7 p x)Zero.
Proof. unfold goal,schema,value;rewrite ArithmeticFusedSymbolicVectorClock.row_sub;reflexivity. Qed.
Definition invoke G p x w(I:derives G(goal p x))(z:derives G(Eq(w 0)Zero))
 (fit:forall i,i<16->derives G(Le(w i)(p 25)))(req:derives G(inputs p x w)):derives G(answer p x w).
Proof. rewrite as_row in I;pose proof(ArithmeticFusedSymbolicVectorClock.use _ 15 _ _ _ _ w I z fit)as H.
 rewrite literal in H;exact(imp_elim _ _ _ H req). Qed.
Lemma pack G p x (use:forall J f(w:env),moves G J f->(forall i,i<16->derives J(Le(w i)(rn f(p 25))))->
 derives J(inputs(mapped(rn f)p)(mapped(rn f)x)w)->derives J(answer(mapped(rn f)p)(mapped(rn f)x)w)):derives G(goal p x).
Proof. rewrite as_row;apply ArithmeticFusedSymbolicVectorClock.intro;intros J f w mv fit z.
 rewrite <-(ArithmeticFusedSymbolicVectorClock.value_ext 16 body
 (ArithmeticFusedSymbolicVectorClock.assignment 7(mapped(rn f)p)(mapped(rn f)x))w _ w).
 - rewrite literal;apply imp_intro;apply(use _ f w);[intros A h;apply under,mv,h|intros;apply under,fit;assumption|apply here].
 - intro i;unfold ArithmeticFusedSymbolicVectorClock.assignment,ArithmeticParallelPassObservation.ren;destruct(Nat.ltb i 7);reflexivity.
 - reflexivity.
Qed.
Lemma put G p x w q(P:derives G(rows p x w q)):derives G(answer p x w).
Proof. apply(ex_intro _ _ q);unfold inst;cbn[subst_formula];rewrite rows_sub.
 unfold mapped,rows;rewrite !ArithmeticEquality.instantiate_shift_term;apply and_intro;[|exact P].
 exact(Workspace.field _ _ _ _ _ 3(and_left _ _ _(and_left _ _ _ P))).
Qed.

Lemma answer_ren p x w f:rename_formula f(answer p x w)=answer(mapped(rn f)p)(mapped(rn f)x)(mapped(rn f)w).
Proof. unfold answer,BEx,Invariant.rows,Rewrite.row;cbn[rename_formula];rewrite Result.pair_ren,fact_rename.
 cbn[map rename_term lift_rename];unfold mapped;rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma credit_ren p x w f:rename_formula f(credit p x w)=credit(mapped(rn f)p)(mapped(rn f)x)(mapped(rn f)w).
Proof. unfold credit;cbn[rename_formula];rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
