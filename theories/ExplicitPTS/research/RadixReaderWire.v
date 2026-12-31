From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits PRAMPortData RAMPortGraph RAMPortAlgebra NetFrontPorts.
From PTSrk.ExplicitPTS.research Require RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Reader.
Context {S:Set}(D:head->S)(W:control->S)(B:NetBits.state->S)(V F:S).
Context (positive:S->bool)(rules:S->S->option(graph@{Set Set Set Set} S nat))(c:nat).
Hypotheses (pd:forall h,positive(D h)=true)(pw:forall k,positive(W k)=false)(pb:forall s,positive(B s)=false).
Hypotheses (rw:forall h k,rules(D h)(W k)=wrow D W V h k)(rb:forall h s,rules(D h)(B s)=brow D W B V F c h s).
Local Notation hit:=(RadixBackendWire.hit positive rules).
Lemma word_pair {A:Set}(f:nat->RAMPortGraph.term S A)o p q:NetWords.fire p=Some q->
 hit(body D f(word_frame W V p)o)1(body D f(word_frame W V q)o).
Proof. destruct p as[k t regs|x];cbn[NetWords.fire];[|discriminate];destruct(inspect t)as[[h xs]|]eqn:E;try discriminate;
 destruct(length regs=?aux k)eqn:L;try discriminate;destruct(NetWords.rule k h)as[rhs|]eqn:R;try discriminate;
 intro H;injection H as <-;rewrite word_plug;cbn[word_frame body];apply RadixBackendWire.firing;rewrite(seen D t f h xs E);
 cbn[encounter];rewrite pd,pw,rw;unfold wrow;rewrite R;cbn[option_map];f_equal;
 apply Nat.eqb_eq in L;pose proof(arity_seen t h xs E)as N;rewrite app_assoc,<-map_app;replace(arity h+aux k)with(length(xs++regs))by(rewrite length_app;lia);
 apply plugged;rewrite wports,length_app,N,L;exact(proj1(rule_integrity _ _ _ R)). Qed.
Lemma bit_pair {A:Set}(f:nat->RAMPortGraph.term S A)o p q:NetBits.fire c p=Some q->
 hit(body D f(bit_frame W B V F p)o)1(body D f(bit_frame W B V F q)o).
Proof. destruct p as[s t regs| |p];cbn[NetBits.fire];[|discriminate|destruct(NetWords.fire p)as[u|]eqn:E;try discriminate;intro H;injection H as <-;apply word_pair,E];
 destruct(inspect t)as[[h xs]|]eqn:E;try discriminate;destruct(length regs=?argc s)eqn:L;try discriminate;destruct(NetBits.rule c s h)as[rhs|]eqn:R;try discriminate;
 intro H;injection H as <-;rewrite bit_plug;cbn[bit_frame body];apply RadixBackendWire.firing;rewrite(seen D t f h xs E);
 cbn[encounter];rewrite pd,pb,rb;unfold brow;rewrite R;cbn[option_map];f_equal;
 apply Nat.eqb_eq in L;pose proof(arity_seen t h xs E)as N;rewrite app_assoc,<-map_app;replace(arity h+argc s)with(length(xs++regs))by(rewrite length_app;lia);
 apply plugged;rewrite bports,length_app,N,L;exact(proj1(rules_linear _ _ _ _ R)). Qed.
Theorem prefix {A:Set}(f:nat->RAMPortGraph.term S A)o n p q:NetBits.run c n p q->
 RadixBackendWire.path positive rules(body D f(bit_frame W B V F p)o)n n(body D f(bit_frame W B V F q)o).
Proof. induction 1;[constructor|eapply RadixBackendWire.step with(v:=1);[apply bit_pair,H|exact IHrun]]. Qed.
End Reader.
Print Assumptions prefix.
