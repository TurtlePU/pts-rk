From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMDeclarations
  Paths ClosedTarget CompactViews CompactMachine CompactScope CompactRecords ParallelJudgments RecordRequests FileBindings PhysicalHeads HeadInputs
  PRAMPortData RAMPortGraph.
From PTSrk.ExplicitPTS.research Require RadixRAMRankEval RadixRAMRankAccess RadixRAMRankWords RadixRAMHeads RadixRAMSourceBank RadixRAMSource RadixRAMScopeRun RadixRAMScopeFacts RadixRAMEvents RadixRAMBuild RadixRAMTrie.
Import ListNotations.
Set Implicit Arguments.
Fixpoint expression xs p c:=match c with
 |product_code l r=>RadixRAMRankEval.Fork p(expression xs(child xs p 0)l)(expression xs(child xs p 1)r)
 |_=>RadixRAMRankEval.Tip p end.
Lemma root_at xs p c:RadixRAMRankEval.root(expression xs p c)=p. Proof. destruct c;reflexivity. Qed.
Lemma expression_mass xs c:forall p h L G,RadixRAMRankEval.mass(expression xs p c)=rank_nodes(rank_expression(classifier(plan_code c h L G))).
Proof. induction c;intros;cbn[expression plan_code classifier rank_expression rank_nodes RadixRAMRankEval.mass];try reflexivity.
 - now rewrite (IHc1 _ h L G),(IHc2 _ (S h)(store L h(erasure(plan_code c1 h L G)))G).
 - destruct(G id)as[?|?|?|[]??];reflexivity. Qed.
Lemma expression_size xs c:forall p,RadixRAMRankEval.mass(expression xs p c)<=nodes(proof_node c).
Proof. induction c;intros p;try destruct name;cbn[expression RadixRAMRankEval.mass proof_node nodes];try lia;specialize(IHc1(child xs p 0));specialize(IHc2(child xs p 1));lia. Qed.
Lemma within rs p x:placed(map RadixRAMTrie.I.decoded rs)p x->p<length rs.
Proof. intro X;pose proof(located_size _ _ _ X)as N;rewrite length_map in N;pose proof(nonempty_size x);lia. Qed.
Lemma raw_word w rs p t:Forall(RadixRAMTrie.I.uniform w)rs->placed(map RadixRAMTrie.I.decoded rs)p(raw_node t)->
 p<length rs/\RadixRAMHeads.head_at rs p=raw_head(map RadixRAMTrie.I.decoded rs)p.
Proof. intros U X;split;[eapply within;exact X|rewrite(@RadixRAMHeads.raw_semantics w rs p t U X);symmetry;now apply raw_head_at]. Qed.
Lemma erased_word w rs g h p c:Forall(RadixRAMTrie.I.uniform w)rs->placed(map RadixRAMTrie.I.decoded rs)p(proof_node c)->scoped_code g h c=true->
 p<length rs/\RadixRAMHeads.head_at rs p=erased_head(map RadixRAMTrie.I.decoded rs)p.
Proof. intros U X S0;split;[eapply within;exact X|rewrite(@RadixRAMHeads.proof_semantics w rs g c U p h X S0);symmetry;eapply first_head;eassumption]. Qed.
Lemma leaf_source w rs D g G c p env L:let xs:=map RadixRAMTrie.I.decoded rs in
 Forall(RadixRAMTrie.I.uniform w)rs->holds_global xs D g G->local_type D p=local_pointer xs p->
 slots xs p env->sources xs env L->placed xs p(proof_node c)->scoped_code g(length env)c=true->
 (forall a b,c<>product_code a b)->source xs D p<>component_rank p/\RadixRAMRankEval.live(length rs)(source xs D p)/\
 RadixRAMRankEval.terminal rs(source xs D p)=rank_before xs D p.
Proof.
 intros xs U Glob Local Slot Heads X Scope Np;pose proof(known_tag _ _ _ X)as Tag;assert(Inp:p<length xs)by(unfold xs;rewrite length_map;now apply(@within rs p(proof_node c))).
 assert(Field:forall i y,nth_error(children_of(proof_node c))i=Some y->placed xs(child xs p i)y)by(intros;eapply located_child;eassumption).
 unfold source,rank_before;rewrite Tag;destruct c;cbn[proof_node top]in Tag|-*.
 - destruct name;cbn[scoped_code scoped_name]in Scope;try discriminate;cbn[top];try rewrite <- (slot_depth _ _ _ Slot),Scope.
   + destruct(@raw_word w rs (statement_pos D i)(G i)U(Glob _ (proj1(Nat.ltb_lt _ _)Scope)))as[Bd Law];split;[discriminate|split;[exact Bd|exact(f_equal rank_of Law)]].
   + cbn[proof_node top]in Tag;rewrite Local;unfold local_pointer;rewrite(@RadixRAMSource.local_payload xs p k Tag).
     destruct(nth_error env k)as[b|]eqn:N;[|apply nth_error_None in N;apply Nat.ltb_lt in Scope;lia].
     rewrite(proj1(lookup_slot _ _ _ _ _ Slot N Inp));destruct(Heads k b N)as(dc&g0&h0&Y&Sc&_).
     destruct(@erased_word w rs g0 h0 (S b) dc U Y Sc)as[Bd Law];split;[discriminate|split;[exact Bd|exact(f_equal rank_of Law)]].
 - split;[discriminate|split;[exact I|reflexivity]].
 - exfalso;apply(Np c1 c2);reflexivity.
 - split;[discriminate|split;[exact I|reflexivity]].
 - cbn[scoped_code]in Scope;repeat rewrite andb_true_iff in Scope.
   destruct(@raw_word w rs _ _ U(Field 1(raw_node B)eq_refl))as[Xb LH].
   destruct(@erased_word w rs g(length env)_ c2 U(Field 3(proof_node c2)eq_refl)ltac:(tauto))as[Yb RH].
   split;[discriminate|split;[split;assumption|exact(f_equal2(fun b a=>match b with universe r=>Some r|zero_index=>rank_of a|other=>None end)LH RH)]].
 - cbn[scoped_code]in Scope;repeat rewrite andb_true_iff in Scope;destruct(@erased_word w rs g(length env)_ c2 U(Field 1(proof_node c2)eq_refl)ltac:(tauto))as[Yb RH].
   split;[discriminate|split;[exact Yb|exact(f_equal rank_of RH)]].
 - cbn[scoped_code]in Scope;apply andb_true_iff in Scope as[Id Ac];apply Nat.ltb_lt in Id;pose proof(Glob id Id)as St;rewrite(ordinary_pi _ _ _ St).
   destruct(G id)as[r|j|k|[]l r];try solve[split;[discriminate|split;[exact I|reflexivity]]].
   destruct(@raw_word w rs _ _ U(located_child _ _ _ 1(raw_node r)St eq_refl))as[Xb LH].
   destruct(@erased_word w rs g(length env)_ c U(Field 0(proof_node c)eq_refl)Ac)as[Yb RH].
   split;[discriminate|split;[split;assumption|exact(f_equal2(fun b a=>match b with universe r=>Some r|zero_index=>rank_of a|other=>None end)LH RH)]]. Qed.
Lemma placed_leaf w rs D g G:let xs:=map RadixRAMTrie.I.decoded rs in
 Forall(RadixRAMTrie.I.uniform w)rs->framed_region xs->holds_global xs D g G->(forall p,local_type D p=local_pointer xs p)->
 forall c p env L,slots xs p env->sources xs env L->placed xs p(proof_node c)->scoped_code g(length env)c=true->
 (forall a b,c<>product_code a b)->
 RadixRAMRankEval.proper rs(source xs D)(expression xs p c)/\RadixRAMRankEval.score rs(source xs D)(expression xs p c)=rank_value(rank_expression(classifier(plan_code c(length env)L G))).
Proof. intros xs U Fr Glob Local c p env L Sl HS X Sc Np.
 assert(Ex:expression xs p c=RadixRAMRankEval.Tip p)by(destruct c;try reflexivity;exfalso;eapply Np;reflexivity).
 destruct(@leaf_source w rs D g G c p env L U Glob (Local p) Sl HS X Sc Np)as[Nc[Live Law]];rewrite Ex;split.
 - split;[eapply within;exact X|split;assumption].
 - etransitivity;[exact Law|];rewrite rank_shape;exact(terminal_rank _ _ _ _ _ _ _ _ Glob Sl HS X Sc Np). Qed.
Theorem placed_rank w rs D g G:let xs:=map RadixRAMTrie.I.decoded rs in
 Forall(RadixRAMTrie.I.uniform w)rs->framed_region xs->holds_global xs D g G->(forall p,local_type D p=local_pointer xs p)->
 forall c p env L,slots xs p env->sources xs env L->placed xs p(proof_node c)->scoped_code g(length env)c=true->
 RadixRAMRankEval.proper rs(source xs D)(expression xs p c)/\RadixRAMRankEval.score rs(source xs D)(expression xs p c)=rank_value(rank_expression(classifier(plan_code c(length env)L G))).
Proof.
 intros xs U Fr Glob Local;induction c;intros p env L Sl HS X Sc.
 all:try solve[apply (@placed_leaf w rs D g G U Fr Glob Local _ p env L Sl HS X Sc);discriminate].
 cbn[scoped_code]in Sc;apply andb_true_iff in Sc as[SL SR].
 pose proof(located_child _ _ _ 0(proof_node c1)X eq_refl)as XL;pose proof(located_child _ _ _ 1(proof_node c2)X eq_refl)as XR.
 pose proof(slot_child _ _ _ 0 _ Fr(proj2(proof_form _))X Sl ltac:(cbn;lia))as S0.
 pose proof(slot_child _ _ _ 1 _ Fr(proj2(proof_form _))X Sl ltac:(cbn;lia))as S1.
 cbn[proof_node top increment Nat.eqb Nat.b2n]in S0,S1.
 destruct(IHc1 _ env L S0 HS XL SL)as[Pl Rl].
 destruct(IHc2 _ (p::env)_ S1 (sources_push _ _ _ _ _ _ _ HS XL SL) XR SR)as[Pr Rr].
 cbn[expression RadixRAMRankEval.proper RadixRAMRankEval.root RadixRAMRankEval.score plan_code classifier rank_expression rank_value];rewrite !root_at;split.
 - split;[eapply within;exact X|split;[unfold source;rewrite(known_tag _ _ _ X);reflexivity|auto]].
 - rewrite Rl,Rr,erased_plan;reflexivity. Qed.

Fixpoint sites(t:RadixRAMEvents.plan):list nat:=match t with RadixRAMEvents.Atom h=>[RadixRAMEvents.offset h]|RadixRAMEvents.One h l=>sites l++[RadixRAMEvents.offset h]
 |RadixRAMEvents.Two h l r=>sites l++sites r++[RadixRAMEvents.offset h]end.
Definition position(f:RadixRAMScopeRun.fact nat):=match f with RadixRAMScopeRun.Plain _ p _|RadixRAMScopeRun.Bound p _ _|RadixRAMScopeRun.Foreign p _ _|RadixRAMScopeRun.Missing p=>p end.
Lemma own_position ds h:position(RadixRAMScopeFacts.own ds h)=RadixRAMEvents.offset h.
Proof. unfold RadixRAMScopeFacts.own,RadixRAMScopeRun.row_value;destruct(RadixRAMEvents.pc h);try reflexivity;destruct(RadixRAMScopeRun.at_level ds(RadixRAMEvents.arg_of(top(RadixRAMEvents.syntax h))));reflexivity. Qed.
Lemma row_positions t:forall ds,map position(RadixRAMScopeFacts.rows ds t)=sites t.
Proof. induction t;intro ds;cbn[RadixRAMScopeFacts.rows sites];rewrite ?map_app,?IHt,?IHt1,?IHt2;cbn[map];now rewrite own_position. Qed.
Lemma listed xs file p:In p(RadixRAMSourceBank.expected_sites xs file)<->In p(sites(RadixRAMEvents.file_plan xs 0 file)).
Proof. unfold RadixRAMSourceBank.expected_sites;rewrite <-in_rev;change(In p(map position(RadixRAMScopeRun.file_facts xs 0 file))<->In p(sites(RadixRAMEvents.file_plan xs 0 file))).
 unfold RadixRAMScopeRun.file_facts;rewrite <-(app_nil_r(RadixRAMEvents.events _)),RadixRAMScopeFacts.annotate_events;cbn[RadixRAMScopeRun.annotate snd];now rewrite app_nil_r,row_positions. Qed.
Lemma root_site t:In(RadixRAMEvents.offset(RadixRAMEvents.root t))(sites t).
Proof. destruct t;cbn[sites RadixRAMEvents.root];rewrite ?in_app_iff;cbn;tauto. Qed.
Lemma proof_site xs p c:In p(sites(RadixRAMEvents.code_plan xs p c)).
Proof. pose proof(root_site(RadixRAMEvents.code_plan xs p c))as R;now rewrite RadixRAMEvents.code_root in R. Qed.
Lemma included_rank xs c:forall p ids,incl(sites(RadixRAMEvents.code_plan xs p c))ids->RadixRAMRankEval.covered ids(expression xs p c).
Proof. induction c;intros p ids Inc;cbn[expression RadixRAMRankEval.covered RadixRAMRankEval.root];split;try solve[apply Inc,proof_site|exact I].
 cbn[RadixRAMEvents.code_plan sites]in Inc;split;[apply IHc1|apply IHc2];intros k In0;apply Inc;rewrite !in_app_iff;tauto. Qed.
Inductive follows(t:RadixRAMEvents.plan):RadixRAMEvents.plan->Prop:=here:follows t t
 |under_one:forall h l,follows t l->follows t(RadixRAMEvents.One h l)
 |under_left:forall h l r,follows t l->follows t(RadixRAMEvents.Two h l r)
 |under_right:forall h l r,follows t r->follows t(RadixRAMEvents.Two h l r).
Lemma followed_sites t u:follows t u->incl(sites t)(sites u).
Proof. induction 1;intros k In0;cbn[sites];rewrite ?in_app_iff;auto. Qed.
Lemma file_cover xs file p c:follows(RadixRAMEvents.code_plan xs p c)(RadixRAMEvents.file_plan xs 0 file)->
 RadixRAMRankEval.covered(RadixRAMSourceBank.expected_sites xs file)(expression xs p c).
Proof. intros Path;apply included_rank;intros k In0;apply listed;exact(followed_sites Path k In0). Qed.
Lemma numeric_keys w ids ps db:Forall(fun k=>length k=w)ps->map number ps=ids->
 (forall k,length k=w->RadixRAMSourceBank.occupied k db<->In k ps)->forall k,length k=w->RadixRAMSourceBank.occupied k db<->In(number k)ids.
Proof. intros W <- Dom k Wk;rewrite Dom by assumption;split;[apply in_map|intro I0;apply in_map_iff in I0 as[j[N J]]].
 assert(Eq:j=k)by(apply RadixRAMTrie.digits_unique;[rewrite Wk;apply(proj1(Forall_forall _ _)W j J)|exact N]);now subst j. Qed.

Theorem proof_rank {Z:Set} w rs raw heads desc ps file g G c p env L:let xs:=map RadixRAMTrie.I.decoded rs in let D:=file_indices xs(entries file)in
 RadixRAMBuild.registered w rs raw->Forall(RadixRAMTrie.I.uniform w)rs->length rs<2^w->RadixRAMHeads.represents w rs 0 heads->RadixRAMSourceBank.represents w(source xs D)desc->
 Forall(fun k=>length k=w)ps->map number ps=RadixRAMSourceBank.expected_sites xs file->(forall k,length k=w->RadixRAMSourceBank.occupied k desc<->In k ps)->
 framed_region xs->holds_global xs D g G->slots xs p env->sources xs env L->placed xs p(proof_node c)->scoped_code g(length env)c=true->
 follows(RadixRAMEvents.code_plan xs p c)(RadixRAMEvents.file_plan xs 0 file)->forall k(o:term RadixRAMRankEval.label Z),RadixRAMRankEval.location p w k->
 exists r n,RadixRAMTrie.W.path RadixRAMRankEval.pos RadixRAMRankEval.table(RadixRAMRankEval.run(RadixRAMRankEval.store raw)(RadixRAMRankEval.store desc)(RadixRAMRankEval.store heads)(RadixRAMRankEval.word k)o)n n(RadixRAMRankEval.act(RadixRAMRankEval.done(RadixRAMRankEval.store raw)(RadixRAMRankEval.store desc)(RadixRAMRankEval.store heads)(RadixRAMRankEval.rank r)o))/\
 RadixRAMRankWords.space(S w)r/\RadixRAMRankWords.numeric r=rank_value(rank_expression(classifier(plan_code c(length env)L G)))/\
 n<=rank_nodes(rank_expression(classifier(plan_code c(length env)L G)))*(130*w+240).
Proof.
 intros xs D M U Q Hd Db Width Map Dom Frame Glob Slots Heads X Sc Sub k o Loc.
 destruct(@placed_rank w rs D g G U Frame Glob(fun _=>eq_refl)c p env L Slots Heads X Sc)as[Proper Value].
 assert(Lim:RadixRAMRankEval.mass(expression xs p c)<=length rs)by(pose proof(expression_size xs c p);pose proof(located_size _ _ _ X)as N;unfold xs in N;rewrite length_map in N;lia).
 destruct(@RadixRAMRankEval.evaluate Z w rs raw heads desc(source xs D)(RadixRAMSourceBank.expected_sites xs file)M U Q Hd Db (@numeric_keys w _ _ desc Width Map Dom)(expression xs p c)Proper(@file_cover xs file p c Sub)Lim k o ltac:(now rewrite root_at))as(r&n&Trace&W&Law&Bound&Cost).
 exists r,n;split;[exact Trace|split;[exact W|split;[exact(eq_trans Law Value)|rewrite <-(expression_mass xs c p);exact Cost]]]. Qed.
Print Assumptions proof_rank.
Print Assumptions placed_rank.
Print Assumptions expression_mass.
