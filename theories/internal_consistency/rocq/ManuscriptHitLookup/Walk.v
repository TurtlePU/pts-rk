(** Inspect the two actual context constructors, then split the original
    lookup on a cons. Only a predecessor lookup uses the induction hypothesis. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticCallArguments
 ArithmeticNormalLookupValues ArithmeticPrefixRules ArithmeticEquality.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptProbeTelescope Require DomainRow LocalRows.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptHitLookup Require Import State Nodes.
From ManuscriptErasureLifting Require Donor.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Lemma previous G e d n D E i T (F:derives G(frame e))(I:derives G(past(both 4 schema)e d))
 (lt:derives G(Le(Succ n)d))(wf:derives G(wfrow(e 1)(e 2)n D E))
 (h:derives G(lookup(e 3)(e 4)D i T)):derives G(found(e 5)(e 7)n T).
Proof. pose proof(ArithmeticPrefixRules.use_row _ _ _ _ I lt)as P;rewrite prop_inst in P.
 exact(State.read _ true _ _ _ _ _ _ F P wf h). Qed.
Lemma cons G e n D E A y i T d (F:derives G(frame e))(I:derives G(past(both 4 schema)e d))
 (lt:derives G(Le(Succ n)d))(bound:derives G(Le(Succ n)(e 0)))
 (wf:derives G(wfrow(e 1)(e 2)n D E))(decl:derives G(erases(e 1)(e 2)n A y))
 (h:derives G(lookup(e 3)(e 4)(TypingProgram.extend D A)i T)):derives G(found(e 5)(e 7)(Succ n)T).
Proof.
 eapply(lookup_cases _ _ _ _ _ _ _ _ (old_raw _ _ F)h).
 - intros J f m edge;rewrite found_ren. pose proof(m _ F)as fm;rewrite frame_ren in fm.
   pose proof(m _ decl)as c;rewrite erases_ren in c.
   exact(Nodes.shift J(act f e)_ _ _ _ (rn f n)_ _ _ fm(m _ bound)(old_raw _ _ fm)(old_six _ _ fm)c edge).
 - intros J f m j t look edge;rewrite found_ren.
   pose proof(m _ F)as fm;rewrite frame_ren in fm.
   pose proof(m _ I)as past0;rewrite past_ren in past0.
   pose proof(m _ wf)as ctx;unfold wfrow in ctx;rewrite fact_rename in ctx.
   pose(r:=previous J(act f e)(rn f d)(rn f n)(rn f D)(rn f E)j t fm past0(m _ lt)ctx look).
   eapply(read_found _ _ _ _ _ _ r);intros K g move v code;rewrite found_ren.
   pose proof(move _ fm)as fm1;rewrite frame_ren in fm1.
   pose proof(move _ edge)as edge1;rewrite Donor.graph_ren in edge1.
   exact(Nodes.shift K(act g(act f e))_ _ _ _ (rn g(rn f n))_ _ _ fm1(move _(m _ bound))
     (dst_raw _ _ fm1)(dst_six _ _ fm1)code edge1).
Qed.
Lemma advance G e d b (models:derives G(subst_formula e(frame Var)))(I:derives G(past(both 4 schema)e d)):
 derives G(instance 4 schema b e d Var).
Proof.
 rewrite frame_sub in models;rewrite point;unfold goal;apply imp_intro,imp_intro.
 match goal with |-derives (?B::?A::?J) _ =>pose(L:=here(A::J)B);pose(W:=under _ B _ (here J A));
   pose(F:=under _ B _ (under _ A _ models));pose(P:=under _ B _ (under _ A _ I))end.
 eapply(LocalRows.inspect _ _ _ _ _ DomainRow.contexts _ _ _ DomainRow.group DomainRow.context_family (old_six _ _ F)W).
 intros op valid;destruct op;cbn in valid;try solve[exfalso;intuition discriminate];
 intros J f x mv locals fields children originals;
 pose proof(mv _ F)as fm;rewrite frame_ren in fm;
 pose proof(mv _ L)as looked;unfold lookup in looked;rewrite fact_rename in looked;
 pose(look:=ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _
   (symmetry _ _ _ (fields 1))(eq_reflexivity _ _)(eq_reflexivity _ _)looked).
 - apply false_elim;exact(ArithmeticNormalLookupValues.empty_lookup _ _ _ _ _ (old_raw _ _ fm)look).
 - rewrite found_ren. apply(Nodes.depth _ _ _ _ _ _ (fields 0)).
   pose proof(mv _ P)as prior;rewrite past_ren in prior.
   pose proof(mv _ (Workspace.field _ _ _ _ _ 0 W))as depthfit.
   assert(bound:derives J(Le(Succ(x 0))(act f e 0))).
   { eapply transitive;[eapply left_equality;[apply symmetry;exact(fields 0)|exact depthfit]|exact(v_fit _ _ fm)]. }
   exact(cons J(act f e)(x 0)(x 1)(x 2)(x 3)(x 6)_ _ (rn f d) fm prior ltac:(eapply right_equality;[exact(fields 0)|apply reflexive]) bound
     (children 0 _ _ eq_refl)(children 1 _ _ eq_refl)look).
Qed.
Theorem run G e n D E i T (F:derives G(frame e))(wf:derives G(wfrow(e 1)(e 2)n D E))
 (h:derives G(lookup(e 3)(e 4)D i T)):derives G(found(e 5)(e 7)n T).
Proof.
 pose proof(BoundedWalk.all 4 schema(frame Var)small advance G e ltac:(rewrite frame_sub;exact F))as A.
 pose proof(all_elim _ _ n A)as cell;rewrite prop_inst in cell.
 exact(State.read _ true _ _ _ _ _ _ F cell wf h).
Qed.
Print Assumptions run.
