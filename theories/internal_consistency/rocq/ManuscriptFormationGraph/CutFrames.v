(** Concrete bounded requests for context, typing and signed equality.
    In weakening mode the first tape identifies the context reached in the
    cut; the second tape goes under binders of the unchanged original operand.
    The formulas contain raw syntax rows and tape digits only. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require CutAppBase CutCodomain CutSpine CutWalk CutCollect CutRequests CutState MeasuredRow RuleGraph ProductRows.
From ManuscriptPassRounds Require Import RoundPath.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormationHeight Require Depth.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticContextInsertionSyntax ArithmeticTypedVariable
 ArithmeticCallSyntax ArithmeticTermTowerBounds ArithmeticClauseInvariant.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation st:=subst_term.
Local Abbreviation ctx:=cj.
Definition syntax cut (e w:env) j y:=
 let pair a b:=CutSpine.act_term cut e(w 5)(w 4)a b in
 Or(And(Eq j(ctx(w 0)(w 1)))(Eq y(ctx(w 2)(w 3))))
 (Or(And(Eq j(tj(w 0)(w 1)(w 13)(w 14)))(And(Eq y(tj(w 2)(w 3)(w 16)(w 17)))
       (And(pair(w 13)(w 16))(pair(w 14)(w 17)))))
 (And(Eq j(ej(w 0)(w 1)(w 13)(w 15)(w 14)))(And(Eq y(ej(w 2)(w 3)(w 16)(w 18)(w 17)))
       (And(pair(w 13)(w 16))(And(pair(w 15)(w 18))(pair(w 14)(w 17))))))).
Definition traces (cut:bool)(e w:env) tape seed:=
 if cut then And(Eq seed(CutCodomain.context e))
   (CutSpine.path true e tape(CutSpine.cut_base e)(w 5)(CutSpine.tip w))
 else And(Eq seed(ctx(w 10)(w 11)))
   (And(Le(w 7)(e 1))
   (And(CutSpine.path true e(w 6)(CutSpine.cut_base e)(w 7)(CutSpine.state(w 8)(w 9)(w 10)(w 11)(w 12)))
       (CutSpine.path false e tape(CutSpine.state(e 12)(e 13)(w 10)(w 11)(w 7))(w 5)(CutSpine.tip w)))).
Definition layout cut e w T j y seed:=And(traces cut e w T seed)(syntax cut e w j y).
Definition template cut:=layout cut(tailvars 23)Var(Var 19)(Var 20)(Var 21)(Var 22).
Definition opened cut:=RoundLogic.locals 19(Var 4)(template cut)[Var 0;Var 1;Var 2;Var 3](tailvars 4).
Lemma bounded_opened cut:bounded(opened cut).
Proof. apply locals_bounded;destruct cut;unfold template,layout,traces,syntax,CutSpine.act_term;
 repeat first[apply CutSpine.path_small|apply ArithmeticOffsetShiftProgram.fact_bounded|apply fact_bounded|apply bounded_and|apply bounded_or|constructor]. Qed.
Lemma layout_sub cut e w T j y base l:subst_formula l(layout cut e w T j y base)=
 layout cut(mapped(st l)e)(mapped(st l)w)(st l T)(st l j)(st l y)(st l base).
Proof. destruct cut;unfold layout,traces,syntax,CutSpine.act_term,ArithmeticOffsetShiftProgram.fact;
 cbn[subst_formula];rewrite !CutSpine.path_sub;repeat rewrite fact_subst;
 unfold CutCodomain.context,CutSpine.cut_base,CutSpine.tip,CutSpine.state,tj,ej,cj;
 repeat first[rewrite RuleGraph.list_sub|rewrite ArithmeticTypedVariable.unary_subst|rewrite ArithmeticCallSyntax.pair_subst|progress cbn[map]];
 repeat rewrite ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma packet cut e w T j y base:RoundLogic.call(template cut)(front 19 w++[T;j;y;base])e=layout cut e w T j y base.
Proof. unfold RoundLogic.call,template;rewrite layout_sub;reflexivity. Qed.
Theorem request G cut e w tape j y seed
 (room:forall i,i<19->derives G(Le(w i)(e 0)))(spine:derives G(traces cut e w tape seed))
 (raw:derives G(syntax cut e w j y)):
 derives G(CutRequests.match_frame(CutCodomain.relation opened)cut e tape j y seed).
Proof.
 assert(p:derives G(RoundLogic.call(opened cut)[tape;j;y;seed]e)).
 { unfold RoundLogic.call at 1;unfold opened;rewrite locals_sub.
   change(derives G(locals 19(e 0)(template cut)[tape;j;y;seed]e)).
   eapply(RoundLogic.introduce G 19 _ _ _ _ w room);rewrite packet;exact(and_intro _ _ _ spine raw). }
 destruct cut;[apply or_right|];exact p.
Qed.
Definition geometry (e:env):=And(CutSpine.certified e(CutSpine.cut_base e))(And(Eq(e 0)(e 5))
 (And(Eq(e 10)(tj(e 12)(e 13)(e 16)(e 14)))(And(Eq(e 11)(e 9))(And(Le(e 1)(e 7))
 (ArithmeticOffsetShiftProgram.model(e 19)(e 6)(Succ(e 5))(e 20)(Succ(e 19))))))).
Lemma geometry_sub e l:subst_formula l(geometry e)=geometry(mapped(st l)e).
Proof. unfold geometry;cbn[subst_formula];rewrite CutSpine.certified_sub,ProductRows.tj_sub,ArithmeticOffsetShiftProgram.model_subst;unfold CutSpine.cut_base,CutSpine.state;rewrite RuleGraph.list_sub;cbn[map];rewrite ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
(* The optional numerical reserve receives only the six named widths/cap.
   It can specialize the fixed syntax workspace without mentioning trees. *)
Definition costs:=list (term*term).
Definition inequalities (X:costs):=ArithmeticClauseInvariant.formulas(map(fun p=>Le(fst p)(snd p))X).
Definition reserve (X:costs)(e:env):=RoundLogic.call (inequalities X) [e 1;e 7;e 8;e 5;e 3;e 19](fun _=>Zero).
Definition ambient X:=And(geometry Var)(reserve X Var).
Definition primitive X:=CutWalk.adapters(CutCodomain.relation opened)(ambient X).
Theorem cut G X W R V H Q S b cap q d D A ds u B g U0 K c h y
 (e:=CutCodomain.window W R V H Q S b cap q d D A ds u B g U0 K)
 (sites:primitive X)(room:derives G(reserve X e))(source:derives G(model W R(Succ W)))(fund:derives G(CutCollect.available e))(width:derives G(Le W b))
 (offset:derives G(ArithmeticOffsetShiftProgram.model U0 S(Succ Q)K(Succ U0)))
 (operand:derives G(fact R(Succ W)Tree[q;tj d D u A]))(family:derives G(fact R(Succ W)Tree[c;CutCodomain.old e]))
 (measured:derives G(Depth.tree V H c h))(sub:derives G(fact R(Succ W)Substitute[Zero;u;B;y]))
 (paid:derives G(Le(CutCodomain.root_cost q h)cap)):
 derives G(MeasuredRow.pack Q S V H(CutCodomain.dest e y)(CutCodomain.root_cost q h)).
Proof.
 refine(CutCodomain.from_family G opened(ambient X) W R V H Q S b cap q d D A ds u B g U0 K c h y
  bounded_opened sites _ source fund width operand family measured sub paid).
 unfold ambient;cbn[subst_formula];rewrite geometry_sub;apply and_intro.
 - apply and_intro;[exact(CutAppBase.root _ e q c operand family width)|].
   repeat apply and_intro;first[apply eq_reflexivity|exact width|exact offset].
 - unfold reserve;rewrite RoundLogic.call_sub;exact room.
Qed.
Print Assumptions request.
Print Assumptions cut.
