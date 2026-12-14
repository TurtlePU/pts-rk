From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From PTSrk.SelfConsistency Require ArithmeticFormulaScopes ArithmeticClauseFormula.
From DirectWitness Require Observation.
From DirectWindow Require Import Window Ground Matrix Ladder Replay Observer Rule Sequent Ports Sheet Fold Proposition Specialize.
Import Core CommonCodes Structural ListNotations E.
Module Scope := ArithmeticFormulaScopes.ArithmeticFormulaScopes.
Lemma term_width t : arity_term t=ArithmeticClauseFormula.ArithmeticClauseFormula.term_bound t.
Proof. induction t;cbn [arity_term ArithmeticClauseFormula.ArithmeticClauseFormula.term_bound];congruence. Qed.
Lemma width a : forall n,Scope.formula_scope n a -> arity a<=n.
Proof.
 induction a;intros n fit;cbn [Scope.formula_scope] in fit;cbn [arity].
 - rewrite (term_width t),(term_width t0);destruct fit;lia.
 - rewrite (term_width t),(term_width t0);destruct fit;lia.
 - lia.
 - destruct fit as [h k];specialize(IHa1 _ h);specialize(IHa2 _ k);lia.
 - destruct fit as [h k];specialize(IHa1 _ h);specialize(IHa2 _ k);lia.
 - destruct fit as [h k];specialize(IHa1 _ h);specialize(IHa2 _ k);lia.
 - specialize(IHa _ fit);lia.
 - specialize(IHa _ fit);lia.
Qed.
Lemma no_added_binder a (closed:Scope.formula_scope 0 a) : sentence([],a)=a.
Proof. change(bind(arity a)a=a);pose proof(width a _ closed);replace(arity a)with 0 by lia;reflexivity. Qed.
Lemma acquired a f p w L : verify a f p w L=true -> reads L zero_env a.
Proof.
 destruct L as [|r [|s l]];try discriminate;unfold verify;repeat rewrite Bool.andb_true_iff;tauto.
Qed.
Section Receiver.
Variable em:forall P:Prop,P \/ ~P.
Variables (names:list sequent)(ws:list wire)(local:writable names ws)(f:pformula).
Hypothesis address:sentence(label names 0)=negative f.
Definition window p w := proj1_sig(readback em names ws local f p w).
Definition agreement p w := proj2_sig(readback em names ws local f p w).
Definition specialize p w : built ε(Arrow(K names ws)(truth(eval(window p w)zero_env(negative f)))).
Proof. rewrite <-address;exact(port _ _ _ (acquired _ _ _ _ _ (agreement p w))). Defined.
Definition attack p w (accept:Observation.accepts f p w=true) : built ε(Arrow(K names ws)Bottom).
Proof. destruct(specialize p w)as [u hu];exists u;
 unfold window in hu;rewrite (rejects _ _ _ _ _ (agreement p w) accept) in hu;exact hu. Defined.
End Receiver.
Print Assumptions specialize.
Print Assumptions attack.
