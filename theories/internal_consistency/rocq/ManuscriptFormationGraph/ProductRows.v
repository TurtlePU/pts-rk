(** The two physical formations exposed by product generation. Both
    proof digits retain their strict height receipt in the given table. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules ArithmeticCallSyntax
 ArithmeticTypedVariable ArithmeticContextInsertionSyntax ArithmeticUniversalBlocks ArithmeticSourcePremiseInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation U:=(unary TSort).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation mapped:=RoundLogic.mapped.
Local Abbreviation rr e op xs:=(fact(e 1)(Succ(e 0))op xs).
(** e = W,R,V,H,d,D,A,B,height cap. w = ds,n,a,b,av,bv,pD,pB. *)
Definition goal (e:env) T:=tj(e 4)(e 5)(pi(e 6)(e 7))T.
Definition data (e w:env):=ArithmeticClauseInvariant.formulas
 [rr e Natural[e 4;w 1];rr e Natural[w 0;Succ(w 1)];rr e Natural[w 2;w 4];rr e Natural[w 3;w 5];
  rr e Tree[w 6;tj(e 4)(e 5)(e 6)(U(w 2))];
  rr e Tree[w 7;tj(w 0)(ext(e 5)(e 6))(e 7)(U(w 3))];
  DepthView.below(e 2)(e 3)(w 6)(e 8);DepthView.below(e 2)(e 3)(w 7)(e 8)].
Definition base:=data(fun i=>Var(8+i))Var.
Definition parts (e:env):=RoundLogic.locals 8(e 0)base [] e.
Lemma tj_sub d D x T s:st s(tj d D x T)=tj(st s d)(st s D)(st s x)(st s T).
Proof. unfold tj;rewrite ArithmeticTypedVariable.unary_subst,!ArithmeticCallSyntax.pair_subst;reflexivity. Qed.
Lemma below_sub V H p h s:subst_formula s(DepthView.below V H p h)=
 DepthView.below(st s V)(st s H)(st s p)(st s h).
Proof. unfold DepthView.below,BEx,Depth.tree,Depth.row;cbn[subst_formula subst_term];rewrite fact_subst;
 cbn[map subst_term];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma data_sub e w s:subst_formula s(data e w)=data(mapped(st s)e)(mapped(st s)w).
Proof. unfold data;cbn[ArithmeticClauseInvariant.formulas subst_formula];rewrite !fact_subst,!below_sub;
 cbn[map subst_term];rewrite !tj_sub,!ArithmeticTypedVariable.unary_subst,ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma body e w:RoundLogic.call base(RoundLogic.front 8 w)e=data e w.
Proof. unfold RoundLogic.call,base;rewrite data_sub;reflexivity. Qed.
Lemma parts_sub e s:subst_formula s(parts e)=parts(mapped(st s)e).
Proof. apply RoundLogic.locals_sub. Qed.
Lemma parts_ren e f:rename_formula f(parts e)=parts(act f e).
Proof. apply RoundLogic.locals_ren. Qed.
Lemma bounded_parts e:bounded(parts e).
Proof. apply RoundLogic.locals_bounded;unfold base,data,DepthView.below,Depth.tree,Depth.row;
 cbn[ArithmeticClauseInvariant.formulas];repeat first[apply fact_bounded|apply bounded_and|apply bounded_ex|constructor]. Qed.
Theorem put G e w (record:derives G(data e w)):derives G(parts e).
Proof.
 eapply(RoundLogic.introduce G 8 _ base [] e w);[|rewrite app_nil_r,body;exact record].
 Ltac take x:=first[exact x|exact(and_left _ _ _ x)|let y:=constr:(and_right _ _ _ x) in take y].
 Ltac field G e op xs i r:=exact(Workspace.field G (e 0)(e 1) op xs i ltac:(take r)).
 intros [|[|[|[|[|[|[|[|i]]]]]]]] ok;try lia;
 [field G e Natural [w 0;Succ(w 1)] 0 record|field G e Natural [e 4;w 1] 1 record|
  field G e Natural [w 2;w 4] 0 record|field G e Natural [w 3;w 5] 0 record|
  field G e Natural [w 2;w 4] 1 record|field G e Natural [w 3;w 5] 1 record|
  field G e Tree [w 6;tj(e 4)(e 5)(e 6)(U(w 2))] 0 record|
  field G e Tree [w 7;tj(w 0)(ext(e 5)(e 6))(e 7)(U(w 3))] 0 record].
Qed.
Theorem take G e Z (P:derives G(parts e))
 (use:forall J f w,mv G J f->derives J(data(act f e)w)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ 8 _ base [] e _ P);intros J f move w fit rows;cbn[map]in rows;
 rewrite app_nil_r,body in rows;exact(use _ _ w move rows). Qed.
Print Assumptions put.
