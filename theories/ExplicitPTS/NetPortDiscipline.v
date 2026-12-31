From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace.
Import ListNotations.
Set Universe Polymorphism.
Lemma none_absent {A}(xs:list(option A)):occurrences xs=0->xs=map Some(unbind xs).
Proof. induction xs as [|[a|]l IH];cbn [occurrences unbind flat_map filter length List.app map];intro H;try discriminate;[reflexivity|f_equal;now apply IH]. Qed.
Lemma none_once {A}(xs:list(option A)):occurrences xs=1->exists u v,xs=map Some u++None::map Some v.
Proof. induction xs as [|[a|]xs IH];cbn [occurrences filter length];intro H;try discriminate.
 - destruct(IH H)as [u [v E]];exists(a::u),v;now rewrite E.
 - exists[],(unbind xs);cbn[map List.app];f_equal;apply none_absent;unfold occurrences;lia. Qed.
Lemma flat_preserved {A B}(f:A->list B)xs ys:Permutation xs ys->Permutation(flat_map f xs)(flat_map f ys).
Proof. induction 1;cbn [flat_map];[constructor|now apply Permutation_app_head|rewrite !app_assoc;apply Permutation_app_tail,Permutation_app_comm|eapply Permutation_trans;eassumption]. Qed.
Lemma bounds_agree {A}(xs ys:list(option A)):Permutation xs ys->occurrences xs=occurrences ys.
Proof. induction 1;unfold occurrences in *;cbn [filter];try destruct x;try destruct y;cbn [length]in *;lia. Qed.
Lemma forward_boundary {S A}(t:term S A)xs:occurrences xs=1->Permutation(names t++unbind xs)(flat_map(fun i=>names(lower t i))xs).
Proof. intro H;destruct(none_once _ H)as [u [v ->]];rewrite unbind_app,slots_raised,flat_map_app;change(unbind(None::map Some v))with(unbind(map Some v));rewrite slots_raised;cbn [flat_map lower];
 assert(M:forall l,flat_map(fun i=>names(lower t i))(map Some l)=l)by(intro l;induction l;cbn;congruence);
 rewrite !M,!app_assoc;apply Permutation_app_tail,Permutation_app_comm. Qed.
Theorem same_boundary {S A}(g h:graph S A):equivalent g h->Permutation(free_names g)(free_names h).
Proof. induction 1;cbn [free_names];try solve[apply Permutation_refl|now apply Permutation_sym|eapply Permutation_trans;eassumption|apply Permutation_app;assumption|apply flat_preserved;assumption|apply Permutation_app_comm];
 rewrite graph_names_sub,unbind_app;cbn[names List.app];change(unbind(None::names(raise t)))with(unbind(names(raise t)));rewrite wires_raised,slots_raised;apply forward_boundary,H. Qed.
Section Arity.
Context {S:Type}(ar:S->nat).
Lemma good_term {A B}(f:A->term S B)t:term_arity ar(sub_term f t)=true<->term_arity ar t=true /\Forall(fun i=>term_arity ar(f i)=true)(names t).
Proof. induction t using terms.
 - cbn;split;[intros T;split;[reflexivity|constructor;[exact T|constructor]]|intros [_ T];inversion T;assumption].
 - cbn [sub_term term_arity names];rewrite length_map,!andb_true_iff;
 assert(M:forallb(term_arity ar)(map(sub_term f)xs)=true<->forallb(term_arity ar)xs=true /\Forall(fun i=>term_arity ar(f i)=true)(flat_map names xs)).
 { induction H as [|x l X L IH];cbn [forallb map flat_map];[split;auto|rewrite !andb_true_iff,X,IH,Forall_app;tauto]. }
 rewrite M;tauto. Qed.
Lemma raised_term {A}(t:term S A):term_arity ar(raise t)=true<->term_arity ar t=true.
Proof. unfold raise;rewrite good_term;split;[tauto|intro T;split;[exact T|apply Forall_forall;reflexivity]]. Qed.
Lemma lifted {A B}(f:A->term S B)xs:Forall(fun i=>term_arity ar(up f i)=true)xs<->Forall(fun i=>term_arity ar(f i)=true)(unbind xs).
Proof. induction xs as [|[a|]xs IH];cbn [unbind flat_map List.app];[split;constructor|rewrite !Forall_cons_iff;cbn [up];rewrite raised_term,IH;tauto|rewrite Forall_cons_iff;cbn [up term_arity];rewrite IH;tauto]. Qed.
Lemma good_graph {A B}(f:A->term S B)(g:graph S A):graph_arity ar(sub_graph f g)=true<->graph_arity ar g=true /\Forall(fun i=>term_arity ar(f i)=true)(free_names g).
Proof. revert B f;induction g;intros B f;cbn [sub_graph graph_arity free_names];[split;auto|rewrite !andb_true_iff,!good_term,Forall_app;tauto|rewrite !andb_true_iff,IHg1,IHg2,Forall_app;tauto|rewrite IHg,lifted;tauto]. Qed.
Lemma forward_shape {A}(t:term S A)xs:occurrences xs=1->(Forall(fun i=>term_arity ar(lower t i)=true)xs<->term_arity ar t=true).
Proof. intro H;destruct(none_once _ H)as [u[v ->]];rewrite Forall_app,Forall_cons_iff;cbn[lower];
 assert(M:forall l,Forall(fun i=>term_arity ar(lower t i)=true)(map Some l))by(intro l;induction l;constructor;auto);specialize(M u)as Y;specialize(M v)as Z;tauto. Qed.
Theorem shape_equiv {A}(g h:graph S A):equivalent g h->(graph_arity ar g=true<->graph_arity ar h=true).
Proof. induction 1;cbn [graph_arity];rewrite ?andb_true_iff in *;try tauto;rewrite good_graph,(forward_shape _ _ H),raised_term;cbn[term_arity];tauto. Qed.
End Arity.
Theorem wires_equiv {S A}(g h:graph S A):equivalent g h->(bound_linear g<->bound_linear h).
Proof. induction 1;cbn [bound_linear];try tauto.
 - rewrite IHequivalent;rewrite(bounds_agree _ _ (same_boundary _ _ H));tauto.
 - rewrite local_sub;change((True /\ bound_linear g)/\occurrences(None::names(raise t)++free_names g)=2<->bound_linear g);
 change(((True /\ bound_linear g)/\ Datatypes.S(occurrences(names(raise t)++free_names g))=2)<->bound_linear g);rewrite none_app,wires_raised,none_raised,H;tauto. Qed.
Definition legal {S A}(ar:S->nat)(g:graph S A):=bound_linear g /\graph_arity ar g=true.
Lemma reconfigured {S A} ar(g h:graph S A):equivalent g h->(legal ar g<->legal ar h).
Proof. intro E;unfold legal;rewrite(wires_equiv _ _ E),(shape_equiv ar _ _ E);tauto. Qed.
Lemma lookup {S A}(xs:list(term S A))d:map(load d xs)(seq 0(length xs))=xs.
Proof. unfold load;revert d;induction xs as [|x xs IH];intro d;cbn [length seq map];[reflexivity|f_equal;rewrite <-seq_shift,map_map;apply IH]. Qed.
Lemma flatten_after {A B C}(f:A->B)(g:B->list C)xs:flat_map(fun i=>g(f i))xs=flat_map g(map f xs).
Proof. induction xs;cbn;congruence. Qed.
Lemma plugged {S A}(ar:S->nat)(b:term S A)xs(g:graph S nat):
 Permutation(free_names g)(seq 0(length xs))->legal ar g->Forall(fun x=>term_arity ar x=true)xs->
 Permutation(free_names(sub_graph(load b xs)g))(flat_map names xs) /\legal ar(sub_graph(load b xs)g).
Proof. intros Edge [W G] Ts;split;[rewrite graph_names_sub;eapply Permutation_trans;[apply (flat_preserved(fun i=>names(load b xs i)) _ _ Edge)|rewrite flatten_after,lookup;apply Permutation_refl]|];split;[apply local_sub,W|apply good_graph;split;[exact G|]];
 apply Forall_forall;intros i I;apply(Permutation_in _ Edge)in I;apply in_seq in I;apply(proj1(Forall_forall _ _)Ts);apply nth_In;lia. Qed.
Lemma from_forallb {A}(f:A->bool)xs:forallb f xs=true->Forall(fun x=>f x=true)xs. Proof. rewrite forallb_forall,Forall_forall;auto. Qed.
Section Reduction.
Context {S:Set}(p:S->bool)ar(T:S->S->option(graph@{Set Set Set Set} S nat))K(Valid:rules_well_formed p ar T K).
Lemma paired {A:Set} x y(g:graph S A):encounter p T x y=Some g->legal ar(equation x y)->
 Permutation(free_names g)(free_names(equation x y)) /\legal ar g.
Proof. destruct x as [i|x xs],y as [j|y ys];try discriminate;cbn [encounter];destruct(p x)eqn:X,(p y)eqn:Y;try discriminate;destruct(T _ _)as [v|]eqn:R;try discriminate;intros E [_ H];inversion E;subst;
 cbn [graph_arity term_arity]in H;rewrite !andb_true_iff,!Nat.eqb_eq in H;destruct H as [[A1 B1][A2 B2]];apply from_forallb in B1,B2;
 destruct(Valid _ _ _ R)as [U [N [W [B [Ar Z]]]]];cbn [free_names names].
 - destruct(plugged ar(node x xs)(xs++ys)v ltac:(rewrite length_app,A1,A2;exact W)(conj B Ar)ltac:(now apply Forall_app))as [P L];rewrite flat_map_app in P;auto.
 - destruct(plugged ar(node x xs)(ys++xs)v ltac:(rewrite length_app,A1,A2;exact W)(conj B Ar)ltac:(now apply Forall_app))as [P L];rewrite flat_map_app in P;split;[eapply Permutation_trans;[exact P|apply Permutation_app_comm]|exact L]. Qed.
Theorem scanned {A:Set}(g h:graph S A)n:scan p T g n h->legal ar g->Permutation(free_names h)(free_names g) /\legal ar h.
Proof. induction 1;intro L;try solve[split;auto using Permutation_refl|now apply paired].
 - destruct L as [[X Y] Form];cbn[graph_arity]in Form;apply andb_true_iff in Form as [P Q];destruct(IHscan1(conj X P))as [N [B E]],(IHscan2(conj Y Q))as [M [C F]];cbn [free_names];split;[apply Permutation_app;assumption|split;[split;assumption|cbn[graph_arity];now apply andb_true_iff]].
 - destruct L as [[X Y] Form];destruct(IHscan(conj X Form))as [N [B E]];cbn [free_names];split;[now apply flat_preserved|split;[split;[exact B|now rewrite (bounds_agree _ _ N)]|exact E]]. Qed.
Theorem reduction {A:Set}(g h:graph S A)n:round p T g n h->legal ar g->Permutation(free_names h)(free_names g) /\legal ar h.
Proof. intros [g0 u v h0 r L V R E] G;pose proof(proj1(reconfigured _ _ _ L)G)as U;destruct(scanned _ _ _ R U)as [P A0];split;
 [eapply Permutation_trans;[apply Permutation_sym,same_boundary,E|eapply Permutation_trans;[exact P|apply Permutation_sym,same_boundary,L]]|apply (proj1(reconfigured _ _ _ E)),A0]. Qed.
Theorem reachable {A:Set}(g h:graph S A)d v:RAMPortTrace.path p T g d v h->legal ar g->Permutation(free_names h)(free_names g) /\legal ar h.
Proof. induction 1;intro G;[split;auto using Permutation_refl|destruct(reduction _ _ _ H G)as [X U];destruct(IHpath U)as [Y W];split;[eapply Permutation_trans;eassumption|exact W]]. Qed.
End Reduction.
