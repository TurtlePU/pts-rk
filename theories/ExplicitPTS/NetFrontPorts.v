From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetBits PRAMPortData RAMPortGraph RAMPortAlgebra RAMPortTrace.
Import ListNotations.
Set Universe Polymorphism.
Section Layout.
Context {S:Set}(D:head->S).
Inductive frame:=wait(s:S)(x:tree)(xs:list tree)|send(s:S)(xs:list tree).
Definition body {A:Set}(f:nat->RAMPortGraph.term S A)(q:frame)o:=match q with
 |wait s x xs=>equation(datum D f x)(node s(map(datum D f)xs++[o]))|send s xs=>equation(node s(map(datum D f)xs))o end.
Definition ports q:=match q with wait _ x xs=>wires x++flat_map wires xs|send _ xs=>flat_map wires xs end.
Definition cells q:=match q with wait _ x xs=>1+NetWords.agents x+fold_right Nat.add 0(map NetWords.agents xs)|send _ xs=>1+fold_right Nat.add 0(map NetWords.agents xs)end.
Definition properly ar q:=match q with wait s _ xs=>ar s=length xs+1|send s xs=>ar s=length xs end.
Definition instantiate env q:=match q with wait s x xs=>wait s(plug env x)(map(plug env)xs)|send s xs=>send s(map(plug env)xs)end.
Lemma internal q i:bound_linear(body var q(var i)). Proof. destruct q;exact I. Qed.
Lemma boundary q i:free_names(body var q(var i))=ports q++[i].
Proof. destruct q;cbn [ports body free_names names];rewrite ?flat_map_app,?fields,?labels;cbn [flat_map names];now rewrite ?app_assoc,?app_nil_r. Qed.
Lemma size_ok q i:size(body var q(var i))=cells q.
Proof. destruct q;cbn [body cells size RAMPortGraph.agents];rewrite ?map_app,?fold_right_app,?counts,?count;cbn;lia. Qed.
Lemma arity_ok ar q i:(forall h,ar(D h)=NetWords.arity h)->properly ar q->graph_arity ar(body var q(var i))=true.
Proof. intros H V;destruct q;cbn [properly]in V;cbn [body graph_arity term_arity];rewrite ?length_app,?length_map,V,?Nat.eqb_refl,?forallb_app,?field_arities,?arities by exact H;cbn;now rewrite ?andb_true_r. Qed.
Lemma plugged {A:Set}(f:nat->RAMPortGraph.term S A)q env b o:Permutation(ports q)(seq 0(length env))->
 sub_graph(load b(map(datum D f)env++[o]))(body var q(var(length env)))=body f(instantiate env q)o.
Proof. intro P;set(g:=load b(map(datum D f)env++[o]));assert(Out:g(length env)=o)by(unfold g,load;rewrite app_nth2 by(rewrite length_map;lia);now rewrite length_map,Nat.sub_diag).
 assert(Entry:forall i,In i(ports q)->g i=datum D f(nth i env Nil)). { intros i I;apply (Permutation_in _ P)in I;apply in_seq in I;unfold g,load;rewrite app_nth1 by(rewrite length_map;lia);replace(nth i(map(datum D f)env)b)with(nth i(map(datum D f)env)(datum D f Nil))by(apply nth_indep;rewrite length_map;lia);apply map_nth. }
 assert(One:forall x,(forall i,In i(wires x)->In i(ports q))->sub_term g(datum D var x)=datum D f(plug env x)). { intros x H;rewrite mapped,glued;apply agreement;intros i I;apply Entry,H,I. }
 assert(Many:forall xs,(forall i,In i(flat_map wires xs)->In i(ports q))->map(sub_term g)(map(datum D var)xs)=map(datum D f)(map(plug env)xs)). { intros xs H;rewrite !map_map;apply map_ext_in;intros x I;apply One;intros i J;apply H,in_flat_map;exists x;auto. }
 destruct q;cbn [body instantiate sub_graph sub_term];rewrite ?map_app;cbn [map sub_term];rewrite Out;f_equal;try f_equal;try apply One;try apply Many;try(apply f_equal2;[apply Many|reflexivity]);cbn [ports];eauto using in_or_app. Qed.
End Layout.
Section Serial.
Context {S:Set}(D:head->S)(W:control->S)(B:NetBits.state->S)(V F:S).
Definition word_frame p:=match p with Meet c t xs=>wait(W c)t xs|Answer x=>send V[x]end.
Definition bit_frame p:=match p with Go s t xs=>wait(B s)t xs|Rejected=>send F[]|Pack n=>word_frame n end.
Definition wrow h k:=option_map(fun q=>body D var(word_frame q)(var(arity h+aux k)))(NetWords.rule k h).
Definition brow c h s:=option_map(fun q=>body D var(bit_frame q)(var(arity h+argc s)))(NetBits.rule c s h).
Lemma wports q:ports(word_frame q)=NetWords.boundary q. Proof. destruct q;cbn;now rewrite ?app_nil_r. Qed.
Lemma bports q:ports(bit_frame q)=NetBits.boundary q. Proof. destruct q;cbn;auto using wports. Qed.
Lemma word_plug env q:word_frame(reconnect env q)=instantiate env(word_frame q). Proof. now destruct q. Qed.
Lemma bit_plug env q:bit_frame(plug_conf env q)=instantiate env(bit_frame q). Proof. destruct q;cbn;auto using word_plug. Qed.
Lemma count_w q:cells(word_frame q)<=1+rhs_size q. Proof. destruct q;cbn;lia. Qed.
Lemma count_b q:cells(bit_frame q)<=1+rhs q. Proof. destruct q;cbn;try lia;apply count_w. Qed.
Variables (ar:S->nat)(positive:S->bool)(rules:S->S->option(graph@{Set Set Set Set} S nat)).
Hypotheses (ad:forall h,ar(D h)=arity h)(aw:forall s,ar(W s)=aux s+1)(ab:forall s,ar(B s)=argc s+1)(av:ar V=1)(af:ar F=0).
Lemma wproper q:well_formed q->properly ar(word_frame q). Proof. destruct q;cbn;intros;congruence. Qed.
Lemma bproper q:right_arity q->properly ar(bit_frame q). Proof. destruct q;cbn;intros;auto using wproper;congruence. Qed.
Definition valid p n g K:=Permutation(free_names g)(seq 0(ar p+ar n)) /\bound_linear g /\graph_arity ar g=true /\size g<=K.
Lemma complete q h i K s:ar s=i+1->Permutation(ports q)(seq 0(arity h+i))->properly ar q->cells q<=K->valid(D h)s(body D var q(var(arity h+i)))K.
Proof. intros Ar P A H;unfold valid;rewrite boundary,size_ok,ad,Ar;split;[replace(arity h+(i+1))with(Datatypes.S(arity h+i))by lia;rewrite seq_S;cbn;now apply Permutation_app_tail|];split;[apply internal|split;auto using arity_ok]. Qed.
Lemma valid_word h k g:wrow h k=Some g->valid(D h)(W k)g 6.
Proof. unfold wrow;destruct(NetWords.rule k h)as [q|]eqn:R;try discriminate;intro E;inversion E;subst;destruct(rule_integrity _ _ _ R)as [P [H A]];eapply complete;[apply aw|rewrite wports;exact P|now apply wproper|pose proof(count_w q);lia]. Qed.
Lemma valid_bit c h s g:brow c h s=Some g->valid(D h)(B s)g(9+c).
Proof. unfold brow;destruct(NetBits.rule c s h)as [q|]eqn:R;try discriminate;intro E;inversion E;subst;destruct(rules_linear _ _ _ _ R)as [P [H A]];eapply complete;[apply ab|rewrite bports;exact P|now apply bproper|pose proof(count_b q);lia]. Qed.
Hypotheses (pd:forall h,positive(D h)=true)(pw:forall k,positive(W k)=false)(pb:forall s,positive(B s)=false).
Variable c:nat.
Hypotheses(rw:forall h k,rules(D h)(W k)=wrow h k)(rb:forall h s,rules(D h)(B s)=brow c h s).
Lemma arity_seen t h xs:inspect t=Some(h,xs)->length xs=arity h. Proof. now destruct t;cbn;intro H;inversion H. Qed.
Lemma word_pair {A:Set}(f:nat->RAMPortGraph.term S A)o p q:NetWords.fire p=Some q->round positive rules(body D f(word_frame p)o)1(body D f(word_frame q)o).
Proof. destruct p as [k t regs|x];cbn [NetWords.fire];[|discriminate];destruct(inspect t)as [[h xs]|]eqn:E;try discriminate;destruct(length regs=?aux k)eqn:L;try discriminate;
 destruct(NetWords.rule k h)as [rhs|]eqn:R;try discriminate;intro H;inversion H;subst;rewrite word_plug;cbn [word_frame body];apply firing;rewrite(seen D t f h xs E);cbn [encounter];rewrite pd,pw,rw;unfold wrow;rewrite R;cbn [option_map];f_equal;
 apply Nat.eqb_eq in L;pose proof(arity_seen t h xs E)as N;rewrite app_assoc,<-map_app;replace(arity h+aux k)with(length(xs++regs))by(rewrite length_app;lia);apply plugged;rewrite wports,length_app,N,L;exact(proj1(rule_integrity _ _ _ R)). Qed.
Lemma bit_pair {A:Set}(f:nat->RAMPortGraph.term S A)o p q:NetBits.fire c p=Some q->round positive rules(body D f(bit_frame p)o)1(body D f(bit_frame q)o).
Proof. destruct p as [s t regs| |p];cbn [NetBits.fire];[|discriminate|destruct(NetWords.fire p)as [u|]eqn:E;try discriminate;intro H;inversion H;subst;apply word_pair,E];
 destruct(inspect t)as [[h xs]|]eqn:E;try discriminate;destruct(length regs=?argc s)eqn:L;try discriminate;destruct(NetBits.rule c s h)as [rhs|]eqn:R;try discriminate;intro H;inversion H;subst;rewrite bit_plug;cbn [bit_frame body];apply firing;rewrite(seen D t f h xs E);cbn [encounter];rewrite pd,pb,rb;unfold brow;rewrite R;cbn [option_map];f_equal;
 apply Nat.eqb_eq in L;pose proof(arity_seen t h xs E)as N;rewrite app_assoc,<-map_app;replace(arity h+argc s)with(length(xs++regs))by(rewrite length_app;lia);apply plugged;rewrite bports,length_app,N,L;exact(proj1(rules_linear _ _ _ _ R)). Qed.
Theorem serial_words {A:Set}(f:nat->RAMPortGraph.term S A)o n p q:NetWords.runs n p q->RAMPortTrace.path positive rules(body D f(word_frame p)o)n n(body D f(word_frame q)o).
Proof. induction 1;[apply RAMPortTrace.idle|eapply RAMPortTrace.step with(v:=1);[apply word_pair,H|exact IHruns]]. Qed.
Theorem serial_bits {A:Set}(f:nat->RAMPortGraph.term S A)o n p q:NetBits.run c n p q->RAMPortTrace.path positive rules(body D f(bit_frame p)o)n n(body D f(bit_frame q)o).
Proof. induction 1;[apply RAMPortTrace.idle|eapply RAMPortTrace.step with(v:=1);[apply bit_pair,H|exact IHrun]]. Qed.
End Serial.
