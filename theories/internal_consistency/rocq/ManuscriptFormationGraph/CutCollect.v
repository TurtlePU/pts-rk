(** Assemble one to four actual recursively returned certificates in a single
    receiving model. Each child may have a different stored height. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require CutState RuleGraph MeasuredGraft GraftBudget Children.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticHornModelSubstitution ArithmeticCallEnvelope ArithmeticPairEnvelope ArithmeticCallBounds
 ArithmeticSuccessorDeductions ArithmeticInductionSyntax ArithmeticTermTowerBounds ArithmeticSubstitutionComposition.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation ans:=CutState.answer.
Local Abbreviation stored:=CutState.stored.
Local Abbreviation budget e s:=(GraftBudget.budget(Workspace.price(e 7))s).
Definition available (e:env):=And(model(e 5)(e 6)(Succ(e 5)))
 (And(Depth.model(e 3)(e 4))(And(Le(Workspace.price(e 7))(e 5))
 (And(Le(Workspace.price(e 5))(e 3))(And(Le(e 8)(e 5))(Le(GraftBudget.limit(Workspace.price(e 7))(e 8))(e 5)))))).
Lemma available_sub e l:subst_formula l(available e)=available(fun i=>subst_term l(e i)).
Proof. unfold available;cbn[subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,Depth.model_sub;reflexivity. Qed.
Lemma available_ren e f:rename_formula f(available e)=available(act f e).
Proof. unfold available;cbn[rename_formula];rewrite model_rename,Depth.model_ren;reflexivity. Qed.
Definition occur G e s js:=forall i j,nth_error js i=Some j->derives G(ans e j s).
Definition within G e s ps:=forall i p,nth_error ps i=Some p->derives G(DepthView.below(e 3)(e 4)p(Succ s)).
Lemma collect_n n:forall (js:list term),length js<=n->forall G e s Z,occur G e s js->
 (forall J f ps,mv G J f->length ps=length js->
 ArithmeticCallEnvelope.field_envelopes J(budget(act f e)(rn f s))ps->
 MeasuredGraft.written J(rn f(e 5))(rn f(e 6))ps(map(rn f)js)->
 within J(act f e)(rn f s)ps->derives J(rename_formula f Z))->derives G Z.
Proof.
 induction n as [|n IH];intros [|j js] bound G e s Z outputs use;try (cbn in bound;lia).
 1,2: rewrite <-(ArithmeticInductionSyntax.rename_identity Z);apply(use G id []);
   first[exact tt|reflexivity|intros A d;rewrite ArithmeticInductionSyntax.rename_identity;exact d|intros i p x;destruct i;discriminate].
 - eapply(CutState.take _ _ _ _ _ (outputs 0 j eq_refl));intros J f p k m row paid.
   assert(tail:occur J(act f e)(rn f s)(map(rn f)js)).
   { intros i a eq0;rewrite nth_error_map in eq0;destruct(nth_error js i)as [z|]eqn:E;inversion eq0;subst.
     pose proof(m _ (outputs(S i) z E))as out;rewrite CutState.answer_ren in out;exact out. }
   eapply(IH (map(rn f)js) ltac:(rewrite length_map;cbn in bound;lia) _ _ _ _ tail);intros K g ps move len cost trees depths.
   rewrite ArithmeticDomainSyntax.rename_formula_comp;set(l:=fun i=>g(f i)).
   pose proof(move _ row)as r;rewrite CutState.stored_ren in r.
   unfold CutState.stored,act in r;cbv beta in r;pose proof(move _ paid)as h;cbn[rename_formula]in h;repeat rewrite ArithmeticEquality.rename_term_comp in h;repeat rewrite ArithmeticEquality.rename_term_comp in r.
   apply(use K l (rn g p::ps)).
   + intros A a;unfold l;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply move,m,a.
   + cbn;rewrite len,length_map;reflexivity.
   + split;[eapply ArithmeticCallEnvelope.enlarge;[apply GraftBudget.mono;exact h|exact(and_left _ _ _ r)]|].
     unfold act in cost;cbv beta in cost;repeat rewrite ArithmeticEquality.rename_term_comp in cost;exact cost.
   + cbn[map MeasuredGraft.written];split;[exact(and_left _ _ _(and_right _ _ _ r))|].
     rewrite map_map in trees;rewrite (map_ext (fun x=>rn g(rn f x))(rn l)) in trees by (exact(fun x=>ArithmeticEquality.rename_term_comp x g f)).
     unfold act in trees;repeat rewrite ArithmeticEquality.rename_term_comp in trees;exact trees.
   + intros [|i] x entry;cbn[nth_error]in entry.
     * inversion entry;subst x;apply(DepthView.put _ _ _ _ _ (rn g k));[apply ArithmeticSuccessorDeductions.successor_monotone;exact h|exact(and_right _ _ _(and_right _ _ _ r))].
     * pose proof(depths _ _ entry)as t;unfold act in t;cbv beta in t;repeat rewrite ArithmeticEquality.rename_term_comp in t;exact t.
Qed.
