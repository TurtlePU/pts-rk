(** A compact donor contains the genuine Code with its subject-dependent
    size account. Both endpoints of each single shift fit the same receiver. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalModelExistence ArithmeticFormulaActions ArithmeticSourceStageSelection ArithmeticTermTowerBounds ArithmeticCallArguments ArithmeticCallSyntax
 ArithmeticPairSquaring ArithmeticSourceModelWitnesses ArithmeticEquality ArithmeticNaturalTotality ArithmeticDigitSubstitution
 ArithmeticSubstitutionComposition ArithmeticDomainSyntax ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticShiftFunctionality.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptErasureShift Require Allocated Carrier.
From ManuscriptErasureLifting Require Export Compact.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation sh:=shift_term.
Definition width b:=Workspace.price(ceiling b).
Definition active U H n t y:=And(erases U H n t y)(Storage.paid t y).
Definition graph W R k t u:=fact R(Succ W) Shift[k;t;u].
Lemma graph_ren W R k t u f:rename_formula f(graph W R k t u)=graph(rn f W)(rn f R)(rn f k)(rn f t)(rn f u).
Proof. unfold graph;rewrite fact_rename;reflexivity. Qed.
Lemma paired_sub U H n t y f:subst_formula f(active U H n t y)=active(subst_term f U)(subst_term f H)(subst_term f n)(subst_term f t)(subst_term f y).
Proof. exact(answer_sub (fun j=>nth j[Zero;Zero;Zero;Zero;Zero;Zero;Zero;U;H]Zero)n t y f). Qed.
Lemma paired_ren U H n t y f:rename_formula f(active U H n t y)=active(rn f U)(rn f H)(rn f n)(rn f t)(rn f y).
Proof. exact(answer_ren (fun j=>nth j[Zero;Zero;Zero;Zero;Zero;Zero;Zero;U;H]Zero)n t y f). Qed.
Lemma width_ren b f:rn f(width b)=width(rn f b).
Proof. unfold width,Workspace.price,ceiling,Storage.exponent;rewrite ArithmeticTermTowerBounds.iterate_rename;cbn[rn];rewrite ArithmeticNaturalTotality.ambient_rename;reflexivity. Qed.
Theorem start G V H W R b U P L n t y(raw:derives G(model W R(Succ W)))(old:derives G(TypingProgram.model V R(Succ W)H))
 (dst:derives G(model U P(Succ U)))(six:derives G(TypingProgram.model U P(Succ U)L))
 (room:derives G(Le(width b)U))(amount:derives G(Le(Add n t)b))(code:derives G(erases V H n t y)):
 derives G(active U L n t y).
Proof.
 pose(e:=fun j=>nth j[V;H;W;R;b;U;P;U;L]Zero).
 exact(Compact.same G e n t y (and_intro _ _ _ old(and_intro _ _ _ raw(and_intro _ _ _ dst(and_intro _ _ _ six(and_intro _ _ _ room room)))))amount code).
Qed.
Definition step U P L n k u y:=BEx(ArithmeticPairSquaring.square y)
 (And(graph(sh U)(sh P)(sh k)(sh y)(Var 0))(active(sh U)(sh L)(Succ(sh n))(sh u)(Var 0))).
Lemma step_ren U P L n k u y f:rename_formula f(step U P L n k u y)=
 step(rn f U)(rn f P)(rn f L)(rn f n)(rn f k)(rn f u)(rn f y).
Proof. unfold step,BEx;cbn [rename_formula];rewrite graph_ren,paired_ren;
 cbn [rn lift_rename];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma put G U P L n k u y v (fee:derives G(Le v(ArithmeticPairSquaring.square y)))
 (edge:derives G(graph U P k y v))(a:derives G(active U L(Succ n)u v)):derives G(step U P L n k u y).
Proof. apply(ex_intro _ _ v);unfold inst,step,graph;cbn [subst_formula];rewrite fact_subst,paired_sub;
 cbn [map subst_term replace_zero];rewrite !ArithmeticEquality.instantiate_shift_term;exact(and_intro _ _ _ fee(and_intro _ _ _ edge a)). Qed.
Lemma recycle G b U P L X S J n k u y (dst:derives G(model U P(Succ U)))(six:derives G(TypingProgram.model U P(Succ U)L))
 (room:derives G(Le(width b)U))(src:derives G(model X S(Succ X)))(old:derives G(TypingProgram.model X S(Succ X)J))
 (cost:derives G(Le(Add(Succ n)u)b))(kc:derives G(Le k b))(yc:derives G(Le y(ceiling b)))
 (written:derives G(Allocated.written X S X J n k u y)):derives G(step U P L n k u y).
Proof.
 eapply ex_elim;[exact written|].
 match goal with |-derives (?A::?G0) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);
 pose(d:=here G0 A);pose(edge:=and_left _ _ _(and_right _ _ _ d));pose(code:=and_right _ _ _(and_right _ _ _ d))end.
 unfold shift_formula;rewrite step_ren.
 pose proof(m _ src)as r;pose proof(m _ dst)as p;rewrite model_rename in r,p.
 pose proof(m _ six)as l;pose proof(m _ old)as h;rewrite model_ren in l,h.
 pose proof(m _ room)as budget;cbn[rename_formula]in budget;rewrite width_ren in budget.
 pose(a:=start _ _ _ _ _ (sh b)_ _ _ _ _ _ r h p l budget(m _ cost)code).
 pose(s:=ArithmeticDigitBounds.extend_left G(Succ n)u).
 pose(lim:=transitive _ _ _ _ s cost).
 pose proof(m _ yc)as yy;cbn[rename_formula]in yy;unfold ceiling,Storage.exponent in yy;cbn[rn]in yy;rewrite ArithmeticNaturalTotality.ambient_rename in yy.
 refine(put _ _ _ _ _ _ _ _ (Var 0)(and_left _ _ _ d) _ a).
 exact(Rebase.shift _ _ _ _ _ _ _ _ _ r p budget (input_bound _ _ _ (m _ kc))yy
 (paid_bound _ _ _ _ (m _ lim)(and_right _ _ _ a))edge).
Qed.
Definition aux G X F (go:forall J f,moves G J f -> forall R H,derives J(model(rn f X)R(Succ(rn f X))) ->
 derives J(TypingProgram.model(rn f X)R(Succ(rn f X))H)->derives J(rename_formula f F)):derives G F.
Proof.
 eapply(ManuscriptSignedShift.Allocated.raw_table G X);intros J f mv R rb raw.
 eapply ex_elim;[exact(TypingProgram.build J(rn f X)R(Succ(rn f X)))|].
 match goal with |-derives (?A::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder J A);pose proof(and_right _ _ _(here C A))as h end.
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(m _ raw)as p;rewrite model_rename in p;cbn[rn]in p;rewrite !ArithmeticEquality.rename_term_comp in p.
 refine(go _ (fun i=>S(f i))(ArithmeticSourceStageSelection.compose _ _ _ _ _ mv m)(sh R)(Var 0)p _).
 match goal with |-derives ?C _=>refine(eq_rect _ (fun z=>derives C(TypingProgram.model z(sh R)(Succ z)(Var 0))) h _ _)end.
 apply ArithmeticEquality.rename_term_comp.
Qed.
(** Every application returns to the very same U,P,L. The sole large table
    lives under existential elimination. The full edge can come from any
    original model. *)
Theorem enter G b U P L W R n k t y u
 (dst:derives G(model U P(Succ U)))(six:derives G(TypingProgram.model U P(Succ U)L))
 (room:derives G(Le(width b)U))(raw:derives G(model W R(Succ W)))
 (before:derives G(Le(Add n t)b))(after:derives G(Le(Add(Succ n)u)b))
 (kn:derives G(Le k n))(from:derives G(active U L n t y))(link:derives G(graph W R k t u)):
 derives G(step U P L n k u y).
Proof.
 pose(kb:=transitive _ _ _ _ kn(transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ n t)before)).
 pose(tb:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left _ n t)before).
 pose(ub:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left _ (Succ n)u)after).
 pose(yb:=paid_bound _ _ _ _ tb(and_right _ _ _ from)).
 pose(edge:=Rebase.shift _ _ _ _ _ _ _ _ _ raw dst room (input_bound _ _ _ kb)(input_bound _ _ _ tb)(input_bound _ _ _ ub)link).
 eapply(aux G(Carrier.receiver U));intros J f mv R0 H0 raw0 six0.
 rewrite step_ren.
 pose proof(mv _ dst)as D;rewrite model_rename in D.
 pose proof(mv _ six)as H;rewrite model_ren in H.
 pose proof(mv _ room)as fee;cbn[rename_formula]in fee;rewrite width_ren in fee.
 pose proof(mv _ yb)as Y;cbn[rename_formula]in Y;unfold ceiling,Storage.exponent in Y;cbn[rn]in Y;rewrite ArithmeticNaturalTotality.ambient_rename in Y.
 pose proof(mv _ edge)as l;change(derives J(rename_formula f(graph U P k t u)))in l;rewrite graph_ren in l.
 pose proof(mv _ from)as active0;rewrite paired_ren in active0.
 assert(fee0:derives J(Le(Carrier.receiver(rn f U))(rn f(Carrier.receiver U)))).
 { unfold Carrier.receiver,Carrier.start,ManuscriptSignedShift.Schedule.receiver,ManuscriptSignedShift.Schedule.shifts,ManuscriptSignedShift.Schedule.middle;rewrite !ArithmeticTermTowerBounds.iterate_rename;apply reflexive. }
 pose(full:=Allocated.at_receiver J(rn f U)(rn f L)(rn f U)(rn f P)(rn f U)_ R0 _ H0 (rn f n)(rn f k)(rn f t)(rn f y)(rn f u)
 (reflexive _ _)(reflexive _ _)fee0 fee0 D H raw0 six0(mv _ kn)(and_left _ _ _ active0)l).
 exact(recycle _ _ _ _ _ _ _ _ _ _ _ _ D H fee raw0 six0 (mv _ after)(mv _ kb)Y full).
Qed.
Lemma width_height G b:derives G(Le(width b)(ArithmeticTermTowerBounds.iterate 288 b)).
Proof.
 change(derives G(Le(Workspace.price(ceiling b))(Workspace.price(ArithmeticTermTowerBounds.iterate 32 b)))).
 apply ArithmeticTermTowerBounds.monotone.
 pose proof(ArithmeticTermTowerBounds.expression_bound(ceiling(Var 0))G(fun _=>b)b(fun _=>reflexive _ _))as d.
 unfold ceiling,Storage.exponent in d;cbn[subst_term]in d;rewrite ArithmeticNaturalTotality.ambient_subst in d.
 eapply transitive;[exact d|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Print Assumptions start.
Print Assumptions enter.
Print Assumptions width_height.
