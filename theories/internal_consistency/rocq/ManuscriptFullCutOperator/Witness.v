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
From ManuscriptFormationGraph Require ProductRows RuleGraph Application.
(** The first eight fields have ProductRows' layout. The last two are the
    decoded maximum and its literal numeral code at this product node. *)
Definition rest (e w:env):=ArithmeticClauseInvariant.formulas
 [rr e Context[w 1;e 5];rr e Scope[w 1;e 6];rr e Scope[Succ(w 1);e 7];
 rr e Maximum[Succ(w 4);w 5;w 8];rr e Natural[w 9;w 8]].
Definition data (e w:env):=And(ProductRows.data e w)(rest e w).
Definition base:=data(fun i=>Var(10+i))Var.
Definition parts (e:env):=RoundLogic.locals 10(e 0)base [] e.
Lemma data_sub e w s:subst_formula s(data e w)=data(mapped(st s)e)(mapped(st s)w).
Proof. unfold data,rest;cbn [subst_formula ArithmeticClauseInvariant.formulas];rewrite ProductRows.data_sub,!fact_subst;reflexivity. Qed.
Lemma data_ren e w f:rename_formula f(data e w)=data(act f e)(act f w).
Proof. unfold data,rest;cbn [rename_formula ArithmeticClauseInvariant.formulas];rewrite Application.data_ren,!fact_rename;reflexivity. Qed.
Lemma body e w:RoundLogic.call base(RoundLogic.front 10 w)e=data e w.
Proof. unfold RoundLogic.call,base;rewrite data_sub;reflexivity. Qed.
Lemma parts_sub e s:subst_formula s(parts e)=parts(mapped(st s)e).
Proof. apply RoundLogic.locals_sub. Qed.
Lemma parts_ren e f:rename_formula f(parts e)=parts(act f e).
Proof. apply RoundLogic.locals_ren. Qed.
Lemma bounded_parts e:bounded(parts e).
Proof. apply RoundLogic.locals_bounded;unfold base,data,rest,ProductRows.data,DepthView.below,Depth.tree,Depth.row;
 cbn[ArithmeticClauseInvariant.formulas];repeat first[apply fact_bounded|apply bounded_and|apply bounded_ex|constructor]. Qed.
Theorem put G e w (record:derives G(data e w)):derives G(parts e).
Proof.
 eapply(RoundLogic.introduce G 10 _ base [] e w);[|rewrite app_nil_r,body;exact record].
 pose(orig:=and_left _ _ _ record);pose(extra:=and_right _ _ _ record).
 Ltac take x:=first[exact x|exact(and_left _ _ _ x)|let y:=constr:(and_right _ _ _ x) in take y].
 Ltac field G e op xs i r:=exact(Workspace.field G (e 0)(e 1) op xs i ltac:(take r)).
 intros [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]] ok;try lia;
 [field G e Natural [w 0;Succ(w 1)] 0 orig|field G e Natural [e 4;w 1] 1 orig|
  field G e Natural [w 2;w 4] 0 orig|field G e Natural [w 3;w 5] 0 orig|
  field G e Natural [w 2;w 4] 1 orig|field G e Natural [w 3;w 5] 1 orig|
  field G e Tree [w 6;tj(e 4)(e 5)(e 6)(U(w 2))] 0 orig|
  field G e Tree [w 7;tj(w 0)(ext(e 5)(e 6))(e 7)(U(w 3))] 0 orig|
  field G e Natural [w 9;w 8] 1 extra|field G e Natural [w 9;w 8] 0 extra].
Qed.
Theorem take G e Z (P:derives G(parts e))
 (use:forall J f w,mv G J f->derives J(data(act f e)w)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ 10 _ base [] e _ P);intros J f move w fit rows;cbn[map]in rows;
 rewrite app_nil_r,body in rows;exact(use _ _ w move rows). Qed.
Print Assumptions put.
