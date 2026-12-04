From Stdlib Require Import Lists.List Lia.
From ManuscriptFormationGraph Require CutState CutCollect CutRequests CutBranches CutPlan CutWalk CutClause RuleGraph MeasuredGraft GraftBudget Children.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedReplay Require Dispatch Inputs.
From ManuscriptOriginalReplay Require Clauses.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticCallCongruence ArithmeticCallSyntax ArithmeticCallEnvelope ArithmeticPairEnvelope ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticInductionSyntax ArithmeticTypedSourceApplicationRules ArithmeticSourceStageSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
From ManuscriptShiftInduction Require Selected.
Local Abbreviation budget e s:=(GraftBudget.budget(Workspace.price(e 7))s).
Definition occur G K e s (c j:env) ys:=forall i y,nth_error ys i=Some y->derives G(Selected.answer K e(c i)(j i)y s).
Definition links G K e (c j:env) ps ys:=forall i y,nth_error ys i=Some y->
 derives G(Selected.link K e(c i)(j i)(CutPlan.at_slot ps i)y).
Lemma link_comp K e c j p y f g:Selected.link K(act g(act f e))c j p y=
 Selected.link K(act (fun i=>g(f i))e)c j p y.
Proof. unfold Selected.link;f_equal;apply RoundLogic.call_ext;intro i;apply ArithmeticEquality.rename_term_comp. Qed.
Lemma collect n:forall (ys:list term),length ys<=n->forall G K e s c j Z,occur G K e s c j ys->
 (forall J f ps,mv G J f->length ps=length ys->
 ArithmeticCallEnvelope.field_envelopes J(budget(act f e)(rn f s))ps->
 MeasuredGraft.written J(rn f(e 5))(rn f(e 6))ps(map(rn f)ys)->
 CutCollect.within J(act f e)(rn f s)ps->
 links J K(act f e)(act f c)(act f j)ps(map(rn f)ys)->derives J(rename_formula f Z))->derives G Z.
Proof.
 induction n as [|n IH];intros [|y ys] bound G K e s c j Z outputs use;try (cbn in bound;lia).
 1,2:rewrite <-(ArithmeticInductionSyntax.rename_identity Z);apply(use G id []);
  first[exact tt|reflexivity|intros A d;rewrite ArithmeticInductionSyntax.rename_identity;exact d|intros i p x;destruct i;discriminate].
 eapply(Selected.read _ _ _ _ _ _ _ _ (outputs 0 y eq_refl));intros J f p k m row paid edge.
 pose(cc:=fun i=>rn f(c(S i)));pose(jj:=fun i=>rn f(j(S i))).
 assert(tail:occur J K(act f e)(rn f s)cc jj(map(rn f)ys)).
 { intros i a eq0;rewrite nth_error_map in eq0;destruct(nth_error ys i)as [z|]eqn:E;inversion eq0;subst.
   pose proof(m _ (outputs(S i) z E))as out;rewrite Selected.moved in out;exact out. }
 eapply(IH(map(rn f)ys)ltac:(rewrite length_map;cbn in bound;lia) _ _ _ _ _ _ _ tail).
 intros I g ps move len cost trees depths tagged;rewrite ArithmeticDomainSyntax.rename_formula_comp;set(l:=fun i=>g(f i)).
 pose proof(move _ row)as r;rewrite CutState.stored_ren in r.
 unfold CutState.stored,act in r;cbv beta in r;pose proof(move _ paid)as h;cbn[rename_formula]in h;
 repeat rewrite ArithmeticEquality.rename_term_comp in h;repeat rewrite ArithmeticEquality.rename_term_comp in r.
 apply(use I l(rn g p::ps)).
 - intros A a;unfold l;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply move,m,a.
 - cbn;rewrite len,length_map;reflexivity.
 - split;[eapply ArithmeticCallEnvelope.enlarge;[apply GraftBudget.mono;exact h|exact(and_left _ _ _ r)]|].
   unfold act in cost;cbv beta in cost;repeat rewrite ArithmeticEquality.rename_term_comp in cost;exact cost.
 - cbn[map MeasuredGraft.written];split;[exact(and_left _ _ _(and_right _ _ _ r))|].
   rewrite map_map in trees;rewrite (map_ext (fun x=>rn g(rn f x))(rn l)) in trees by (exact(fun x=>ArithmeticEquality.rename_term_comp x g f)).
   unfold act in trees;repeat rewrite ArithmeticEquality.rename_term_comp in trees;exact trees.
 - intros [|i] x entry;cbn[nth_error]in entry.
   + inversion entry;subst x;apply(DepthView.put _ _ _ _ _ (rn g k));[apply ArithmeticSuccessorDeductions.successor_monotone;exact h|exact(and_right _ _ _(and_right _ _ _ r))].
   + pose proof(depths _ _ entry)as t;unfold act in t;cbv beta in t;repeat rewrite ArithmeticEquality.rename_term_comp in t;exact t.
 - intros [|i] x entry;cbn[map nth_error]in entry.
   + inversion entry;subst x;pose proof(move _ edge)as next;rewrite Selected.link_ren,link_comp in next;unfold act in next;cbv beta in next;
     repeat rewrite ArithmeticEquality.rename_term_comp in next;exact next.
   + rewrite map_map in tagged.
     rewrite (map_ext (fun x=>rn g(rn f x))(rn l)) in tagged by (exact(fun x=>ArithmeticEquality.rename_term_comp x g f)).
     pose proof(tagged i x entry)as sub;rewrite link_comp in sub;unfold act,cc,jj in sub;cbv beta in sub;repeat rewrite ArithmeticEquality.rename_term_comp in sub;exact sub.
Qed.
