From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetControl NetCircuit NetBatch PRAMStencil PRAMSourceTape PRAMGeneratorMachine PRAMScriptCost PRAMScriptAssembly PRAMStencilScript.
Import ListNotations.
Section Steps.
Context {e:engine} (op:nat->nat) (H:available e op).
Local Notation run:=(@executes e).
Lemma state_copy j E a:copyable E->copyable a->copyable (state j E a).
Proof. intros;repeat constructor;auto using number_copy. Qed.
Lemma index_at j E a:copyable E->copyable a->run index (state j E a) (nat_word j) (20*(1+agents(state j E a))).
Proof. intros;eapply weaken;[apply project_left;now constructor|cbn [state agents];lia]. Qed.
Lemma saved_at j E a:copyable a->run saved (state j E a) E (20*(1+agents(state j E a))).
Proof. intros;eapply weaken;[eapply seq;[apply project_right,number_copy|apply project_left;assumption]|cbn [state agents];lia]. Qed.
Lemma output_at j E a:copyable E->run output (state j E a) a (20*(1+agents(state j E a))).
Proof. intros;eapply weaken;[eapply seq;[apply project_right,number_copy|apply project_right;assumption]|cbn [state agents];lia]. Qed.
Lemma scoped_at j f w a:Forall copyable w->copyable a->
 run scoped (state j (environment f w) a) (environment (j::f) (a::w)) (150*(1+agents(state j (environment f w) a))).
Proof.
 intros W A;pose proof(env_copy f w W) as E;pose proof(state_copy j _ _ E A) as S.
 eapply weaken.
 - apply fan;[exact S|apply fan;[exact S|apply index_at;assumption|eapply seq;[apply saved_at;exact A|apply project_left,copyable_chain;exact W]]|].
   apply fan;[exact S|apply output_at;exact E|eapply seq;[apply saved_at;exact A|apply project_right,copyable_chain,fields_copy]].
 - cbn [state environment agents];lia.
Qed.
Lemma step_at p j f w a y fee:Forall copyable w->copyable a->run p (environment (j::f) (a::w)) y fee->
 run (repeat_step p) (state j (environment f w) a) (state (S j) (environment f w) y)
 (300*(1+agents(state j (environment f w) a))+fee+price op (nat_word j) (nat_word (S j))).
Proof. intros W A P;pose proof(env_copy f w W) as E;pose proof(state_copy j _ _ E A) as S.
 eapply weaken.
 - apply fan;[exact S|eapply seq;[apply index_at;assumption|apply H;apply (one increment j);cbn;tauto]|].
   apply fan;[exact S|apply saved_at;assumption|eapply seq;[apply scoped_at;assumption|exact P]].
 - lia.
Qed.
Lemma seed_at p f w y fee:Forall copyable w->run p (environment f w) y fee->run (seed_state p) (environment f w)
 (state 0 (environment f w) y) (50*(1+agents(environment f w))+fee).
Proof. intros W P;pose proof(env_copy f w W) as E;eapply weaken.
 - apply fan;[exact E|apply fixed_tree;exact E|apply fan;[exact E|apply identity|exact P]].
 - lia.
Qed.
Lemma clock_at s f w:Forall copyable w->run (seed_clock s) (environment f w) (port_node(read f s))
 (2+arith_cost op s f w+price op (num f s) (port_node(read f s))).
Proof. intro W;apply seq with(y:=num f s);[now apply arithmetic_at|apply H;apply expand]. Qed.
End Steps.
