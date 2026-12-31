From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetNativeRules NetDispatcher NetProbeRollback NetProbeRules NetOutputRule NetDispatchSites
 PRAMPatternRules PRAMPatternSelection PRAMDispatchSubstitution.
Import ListNotations.
Inductive signal:=returned_roots|positive(h:head).
Definition plain k:=match k with
 |launch ps=>search ps(Wire 0)|accept=>found(Wire 0)|reject=>miss(Wire 0)
 |forward p ps cs seen t v=>checking p ps cs seen(links 0 t)(links t v)
 |reverse ps seen t v=>retreat ps seen(links 0 t)(links t v)end.
Definition template k h:=match k,h with forward p ps cs seen(S t)v,positive q=>
 checking p ps cs seen(whole q::links(arity q)t)(links(arity q+t)v)|_,_=>plain k end.
Lemma opaque_template k:template k returned_roots=plain k. Proof. destruct k;try destruct todo;reflexivity. Qed.
Definition pending k:=match k with forward _ _ (test _::_) _ (S _) _=>true|_=>false end.
Definition selected k i:=match i with returned_roots=>negb(pending k)|positive _=>pending k end.
Definition slot s:=match s with checking _ _ (test _::_) _ (x::ts) vs=>Some(x,ts,vs)|_=>None end.
Definition capture s:=match slot s with
 |Some(x,ts,vs)=>match inspect x with Some(h,ch)=>Some(positive h,ch++ts++vs)|None=>None end
 |None=>Some(returned_roots,roots s)end.

Lemma fields ts vs:
 map(plug(ts++vs))(links 0(length ts))=ts /\ map(plug(ts++vs))(links(length ts)(length vs))=vs.
Proof. split;[exact(references [] ts vs)|pose proof(references ts vs [])as H;now rewrite app_nil_r in H]. Qed.
Lemma plain_plug s:substitute(roots s)(plain(site s))=s.
Proof. destruct s;cbn [plain site substitute roots];try reflexivity;
 match goal with |-context [map(plug(?ts++?vs))_]=>destruct(fields ts vs)as [-> ->];reflexivity end. Qed.
Lemma children x h ch:inspect x=Some(h,ch)->length ch=arity h.
Proof. destruct x;cbn [inspect];intro G;try discriminate;inversion G;reflexivity. Qed.
Lemma positive_plug p ps cs seen x ts vs h ch:inspect x=Some(h,ch)->
 substitute(ch++ts++vs)(template(site(checking p ps cs seen(x::ts)vs))(positive h))=
 checking p ps cs seen(x::ts)vs.
Proof. intro H;pose proof(children _ _ _ H)as Size;cbn [site template length substitute map];rewrite(make_head _ _ _ H),<-Size;
 rewrite(references ch ts vs);assert(F:map(plug(ch++ts++vs))(links(length ch+length ts)(length vs))=vs).
 { rewrite <-length_app,app_assoc;apply fields. } now rewrite F. Qed.
Lemma slot_none s:slot s=None->pending(site s)=false /\head_ready(plain(site s)).
Proof. destruct s as [|p ps [|[|h] cs] seen [|x ts] vs| | | ];cbn [slot pending site plain head_ready length links map seq];try discriminate;intuition. Qed.
Lemma whole_ready h:exists k ch,NetWords.inspect(whole h)=Some(k,ch).
Proof. destruct h;eexists;eexists;reflexivity. Qed.
Lemma captured s:head_ready s->exists key env,
 capture s=Some(key,env) /\selected(site s)key=true /\head_ready(template(site s)key) /\substitute env(template(site s)key)=s.
Proof. intro Ready;destruct(slot s)as [[[x ts] vs]|]eqn:H.
 - destruct s as [|p ps [|[|want] cs] seen [|y ys] zs| | | ];try discriminate;inversion H;subst.
   destruct Ready as [h[ch E]];exists(positive h),(ch++ts++vs);unfold capture;rewrite H,E;split;[reflexivity|split;[reflexivity|split;[apply whole_ready|now apply positive_plug]]].
 - exists returned_roots,(roots s);unfold capture;rewrite H;destruct(slot_none _ H)as [F R];
   split;[reflexivity|split;[unfold selected;now rewrite F|rewrite opaque_template;split;[exact R|apply plain_plug]]].
Qed.
Definition ports_ok s:=let before:=edges s in let after:=edges(step s)in conserved after before.
Definition rule k h:=let src:=template k h in
 if selected k h && ports_ok src then Some(step src) else None.
Definition signals:=returned_roots::map positive NetNativeRules.heads.
Definition table stock:=flat_map(fun k=>map(fun h=>(k,h))signals)(NetDispatchSites.table stock).
Definition size s:=fold_right Nat.add 0(map agents(roots s)).
Definition created stock:=fold_right Nat.max 0(map(fun kh=>size(step(template(fst kh)(snd kh))))(table stock)).
Lemma member stock k h:In k(NetDispatchSites.table stock)->In(k,h)(table stock).
Proof. intro K;apply in_flat_map;exists k;split;[exact K|apply in_map_iff;exists h;split;[reflexivity|destruct h;[now left|right;apply in_map,all_heads]]]. Qed.
Lemma finite_size stock k h:In(k,h)(table stock)->size(step(template k h))<=created stock.
Proof. unfold created;generalize(table stock);intros l;induction l as [|[a b] ls IH];cbn [In map fold_right fst snd];[contradiction|].
 intros [E|I];[inversion E;subst;apply Nat.le_max_l|eapply Nat.le_trans;[apply IH,I|apply Nat.le_max_r]]. Qed.
Lemma counts xs ys:Permutation xs ys->conserved xs ys=true.
Proof. intro P;apply forallb_forall;intros i _;apply Nat.eqb_eq;induction P;cbn;auto;try solve[destruct(Nat.eq_dec _ _);lia].
 - repeat destruct(Nat.eq_dec _ _);lia.
 - lia. Qed.
Lemma mapped_shape env s:stock_ok(substitute env s)<->stock_ok s.
Proof. destruct s;reflexivity. Qed.
Lemma mapped_ports env s:exact_ports(substitute env s)<->exact_ports s.
Proof. destruct s as [|p ps [|i cs] seen [|x ts] vs| | | ];cbn [exact_ports substitute map];try reflexivity;now rewrite length_map. Qed.
Theorem linear_rule stock k h t:In(k,h)(table stock)->rule k h=Some t->
 Permutation(edges t)(edges(template k h)) /\size t<=created stock.
Proof. intros I;unfold rule;destruct(selected k h && ports_ok(template k h))eqn:C;[|discriminate];intro E;inversion E;subst;
 apply andb_true_iff in C as [_ P];split;[now apply NetNativeRules.conservation|now apply finite_size]. Qed.
Theorem actual stock s:Forall PRAMPatternRules.linear stock->NetDispatchSites.valid stock s->head_ready s->
 exists k h env rhs, k=site s /\In(k,h)(table stock) /\ capture s=Some(h,env) /\rule k h=Some rhs /\
 substitute env(template k h)=s /\substitute env rhs=step s.
Proof. intros L V H;destruct(captured s H)as [h[env [E [S [R P]]]]];set(k:=site s);fold k in S,R,P.
 exists k,h,env,(step(template k h));split;[reflexivity|split;[apply member,registered,V|split;[exact E|split;[|split;[exact P|now rewrite <-natural, P]]]]].
 assert(C:stock_ok(template k h))by(apply(proj1(mapped_shape env _));rewrite P;apply(valid_stock stock s L V)).
 assert(A:exact_ports(template k h))by(apply(proj1(mapped_ports env _));rewrite P;apply(valid_ports stock s V)).
 unfold rule;rewrite S;cbn [andb];unfold ports_ok;rewrite(counts _ _(PRAMDispatchSubstitution.conservation _ C A));reflexivity.
Qed.
