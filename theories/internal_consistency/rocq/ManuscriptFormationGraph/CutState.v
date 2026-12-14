(** A cut request names one source tree, its certified height, the destination
    judgment and the current base-context certificate. The operand of the cut
    lives in the fixed environment, outside the recursive request. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require GraftBudget MeasuredGraft RuleGraph.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Export BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticCallEnvelope ArithmeticPairEnvelope ArithmeticTermTowerBounds ArithmeticRawExponentBudget ArithmeticNumericEnvelopes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation rr W R op xs:=(fact R(Succ W)op xs).
(* e: quantifier width, source width/model, depth width/model, output
   width/model, syntax bound, height cap, original operand code/label/height.
   v: source code/label/height, destination label, frame code,
   seed code/label/height. *)
Definition stored (e:env) j p k:=And
 (ArithmeticPairEnvelope.envelope(GraftBudget.budget(Workspace.price(e 7))k)p)
 (And(rr(e 5)(e 6)Tree[p;j])(Depth.tree(e 3)(e 4)p k)).
Definition out_body (e:env) j s p k:=And(stored e j p k)(Le k s).
Definition out_pattern:=out_body(fun i=>Var(4+i))(Var 2)(Var 3)(Var 0)(Var 1).
Definition answer (e:env) j s:=RoundLogic.locals 2(e 5)out_pattern[j;s]e.
Lemma stored_sub e j p k l:subst_formula l(stored e j p k)=stored(RoundLogic.mapped(st l)e)(st l j)(st l p)(st l k).
Proof. unfold stored,Depth.tree,Depth.row;cbn[subst_formula];rewrite !fact_subst.
 unfold ArithmeticPairEnvelope.envelope,GraftBudget.budget;cbn[subst_formula subst_term];rewrite ArithmeticRawExponentBudget.exponent_subst;reflexivity. Qed.
Lemma stored_ren e j p k f:rename_formula f(stored e j p k)=stored(act f e)(rn f j)(rn f p)(rn f k).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,stored_sub;unfold stored,act,RoundLogic.mapped;rewrite !ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma out_fields e j s w:RoundLogic.call out_pattern(RoundLogic.front 2 w++[j;s])e=out_body e j s(w 0)(w 1).
Proof. unfold RoundLogic.call,out_pattern,out_body;cbn[subst_formula];rewrite stored_sub;reflexivity. Qed.
Lemma answer_sub e j s l:subst_formula l(answer e j s)=answer(RoundLogic.mapped(st l)e)(st l j)(st l s).
Proof. unfold answer;rewrite RoundLogic.locals_sub;reflexivity. Qed.
Lemma answer_ren e j s f:rename_formula f(answer e j s)=answer(act f e)(rn f j)(rn f s).
Proof. unfold answer;rewrite RoundLogic.locals_ren;reflexivity. Qed.
Lemma cheap e j s:bounded(answer e j s).
Proof. apply RoundLogic.locals_bounded;unfold out_pattern,out_body,stored,Depth.tree,Depth.row;
 repeat first[apply fact_bounded|apply bounded_and|constructor]. Qed.
Theorem put G e j s p k (row:derives G(stored e j p k))(paid:derives G(Le k s))(fit:derives G(Le s(e 5))):derives G(answer e j s).
Proof. pose(w:=fun i=>match i with 0=>p|_=>k end).
 eapply(RoundLogic.introduce G 2 _ out_pattern[j;s]e w).
 - intros [|[|i]] n;try lia;[exact(Workspace.field _ _ _ _ _ 0(and_left _ _ _(and_right _ _ _ row)))|exact(transitive _ _ _ _ paid fit)].
 - rewrite out_fields;exact(and_intro _ _ _ row paid).
Qed.
Theorem take G e j s Z (row:derives G(answer e j s))
 (use:forall J f p k,mv G J f->derives J(stored(act f e)(rn f j)p k)->derives J(Le k(rn f s))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ 2 _ out_pattern[j;s]e _ row);intros J f m w bs x;cbn[map]in x;rewrite out_fields in x.
 exact(use J f(w 0)(w 1)m(and_left _ _ _ x)(and_right _ _ _ x)). Qed.
Definition rate (e:env):=Add(numeral 2)(e 11).
Definition charge (cut:bool)(e v:env):=Add(v 7)(if cut then Mul(rate e)(v 2) else v 2).
Definition ready (req:bool->formula) cut (e v:env) s:=And
 (RoundLogic.call(req cut)[v 4;v 1;v 3;v 6]e)
 (And(rr(e 1)(e 2)Tree[v 0;v 1])(And(Depth.tree(e 3)(e 4)(v 0)(v 2))
 (And(stored e(v 6)(v 5)(v 7))(And(Le(charge cut e v)s)(Le s(e 8)))))).
Definition job req cut (e v:env) s:=Imp(ready req cut e v s)(answer e(v 3)s).
Definition body req cut:=job req cut(fun i=>Var(9+i)) Var(Var 8).
Lemma job_sub req cut e v s l:subst_formula l(job req cut e v s)=
 job req cut(RoundLogic.mapped(st l)e)(RoundLogic.mapped(st l)v)(st l s).
Proof. unfold job,ready,Depth.tree,Depth.row;cbn[subst_formula];rewrite answer_sub,RoundLogic.call_sub,!fact_subst,stored_sub;destruct cut;reflexivity. Qed.
Lemma ready_ren req cut e v s f:rename_formula f(ready req cut e v s)=ready req cut(act f e)(act f v)(rn f s).
Proof. unfold ready,Depth.tree,Depth.row;cbn[rename_formula];rewrite RoundLogic.call_ren,!fact_rename,stored_ren;destruct cut;reflexivity. Qed.
Lemma instantiate req cut e v s:instance 8(body req)cut e s v=job req cut e v s.
Proof. unfold instance,body;rewrite job_sub;reflexivity. Qed.
Lemma bounded_body req (small:forall cut,bounded(req cut)) cut:bounded(body req cut).
Proof. unfold body,job,ready,stored,Depth.tree,Depth.row;apply bounded_imp;[|apply cheap];
 repeat first[apply RoundLogic.call_bounded,small|apply fact_bounded|apply bounded_and|constructor]. Qed.
