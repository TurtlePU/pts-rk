(** Hilbert soundness and the exact behavior of the classical abbreviations
    in the interpretation with answer B. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Hilbert Theories HSetoidSemantics HFiniteMarginSemantics
 RelationalInterpretation HInterpretation.
From Pi1Limits Require RelativeR RelativeRecovery FirstOrderModel.
Unset Implicit Arguments.
Section Interpretation.
Variable B:Prop.
Variable M:h_setoid_structure.
Local Abbreviation J:=(RelativeR.J B).
Local Abbreviation val:=(RelativeRecovery.interpret B M).
Lemma stable p v:J(val v p)->val v p.
Proof.
 revert v;induction p;intro v;cbn [RelativeRecovery.interpret];unfold RelativeR.J in *;try tauto.
 - intros h hp;apply IHp2;intro deny;apply h;intro f;apply deny,f,hp.
 - intros h x;apply IHp;intro deny;apply h;intro all;apply deny,all.
Qed.
Lemma conjunction v p q:val v(And p q) <-> val v p /\val v q.
Proof.
 unfold And;change (((val v p->val v q->B)->B) <-> val v p /\ val v q).
 split;[intro h;split;apply stable;intro deny;apply h;auto|intros [hp hq] f;auto].
Qed.
Lemma alternative v p q:val v(Or p q) <-> J(val v p \/ val v q).
Proof.
 unfold Or;change (((val v p->B)-> val v q) <-> J(val v p \/ val v q)).
 split;[intros f deny;apply deny;right;apply f;intro hp;apply deny;now left|].
 intros h no;apply stable;intros deny;apply h;intros [hp|hq];auto.
Qed.
Lemma existential v p:val v(Ex p) <-> J(exists x,val(hs_extend M x v)p).
Proof. unfold Ex;cbn [RelativeRecovery.interpret];unfold RelativeR.J;firstorder. Qed.
Lemma substitution p v s:val v(subst s p) <-> val(fun i=>hs_term_denote M v(s i))p.
Proof.
 revert v s;induction p as [a c|f a|f a c|f a c e|p ih q jh|p ih|p ih];intros v s.
 - exact(RelativeR.congr B _ _ (hs_formula_denote_subst M v s (Eq a c))).
 - exact(RelativeR.congr B _ _ (hs_formula_denote_subst M v s (Rel1 f a))).
 - exact(RelativeR.congr B _ _ (hs_formula_denote_subst M v s (Rel2 f a c))).
 - exact(RelativeR.congr B _ _ (hs_formula_denote_subst M v s (Rel3 f a c e))).
 - cbn;now rewrite ih,jh.
 - cbn;now rewrite ih.
 - cbn;apply FirstOrderModel.all_ext;intro x;rewrite ih.
   apply RelativeRecovery.interpret_ext;intros [|i];cbn;[reflexivity|now rewrite hs_term_denote_ren].
Qed.
Lemma ext p k (fits:scoped k p=true) v u:
 (forall i,i<k->v i=u i)->(val v p<->val u p).
Proof.
 revert k fits v u;induction p as [a c|f a|f a c|f a c e|p ih q jh|p ih|p ih];intros k fits v u eq.
 - exact(RelativeR.congr B _ _ (hfm_h_ext_scoped M (Eq a c) k v u fits eq)).
 - exact(RelativeR.congr B _ _ (hfm_h_ext_scoped M (Rel1 f a) k v u fits eq)).
 - exact(RelativeR.congr B _ _ (hfm_h_ext_scoped M (Rel2 f a c) k v u fits eq)).
 - exact(RelativeR.congr B _ _ (hfm_h_ext_scoped M (Rel3 f a c e) k v u fits eq)).
 - cbn in fits;apply andb_true_iff in fits as [hp hq];cbn.
   rewrite(ih _ hp _ _ eq),(jh _ hq _ _ eq);reflexivity.
 - cbn;now rewrite(ih _ fits _ _ eq).
 - cbn;apply FirstOrderModel.all_ext;intro x;apply (ih (S k) fits);intros [|i] le;cbn;[reflexivity|apply eq;lia].
Qed.
Lemma at_slot p (fits:scoped 1 p=true) a v:
 val v(instantiate1 p a) <-> val(fun _=>hs_term_denote M v a)p.
Proof. unfold instantiate1;rewrite substitution;apply(ext p 1 fits);intros [|i] le;[reflexivity|lia]. Qed.
Lemma sound (laws:RelativeRecovery.laws B M)p (proof:Provable TH p):forall v,val v p.
Proof.
 induction proof;intro v;[eapply laws;eauto|exact(IHproof1 v(IHproof2 v))|intro x;apply IHproof].
Qed.
Definition eqv x y:=J(hs_equality M x y).
Definition member x y:=J(hs_membership M x y).
Variable laws:RelativeRecovery.laws B M.
Lemma refl x:eqv x x.
Proof. exact(laws(LEqRefl (Var 0))_ eq_refl(fun _=>x)). Qed.
Lemma euclid x y z:eqv x y->eqv x z->eqv y z.
Proof. exact(laws(LEqEuclid (Var 0)(Var 1)(Var 2))_ eq_refl(fun n=>match n with 0=>x|1=>y|_=>z end)). Qed.
Lemma sym x y:eqv x y->eqv y x.
Proof. intro h;apply(euclid x y x h),refl. Qed.
Lemma mem_congr a b c d:eqv a b->eqv c d->(member a c<->member b d).
Proof.
 intros eq1 eq2;pose(v:=fun i=>match i with 0=>a|1=>b|2=>c|_=>d end).
 pose proof(laws(LRel2 0 (Var 0)(Var 1)(Var 2)(Var 3))_ eq_refl v eq1 eq2)as h.
 pose(l:=Rel2 0 (Var 0)(Var 2));pose(r:=Rel2 0 (Var 1)(Var 3)).
 exact(proj1(conjunction v (Imp l r)(Imp r l))h).
Qed.
End Interpretation.
Print Assumptions substitution.
Print Assumptions sound.
