From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetInput NetDispatcher NetDispatchCompiled NetDispatchSites PRAMState PRAMSourceTape PRAMCodePattern
 PRAMDispatchSubstitution PRAMDispatchTemplates PRAMDispatchLocal PRAMCompiledLocal PRAMPortData PRAMPortDispatch PRAMPortDispatchTable RAMPortGraph PRAMActivePair.
Import ListNotations.
Set Universe Polymorphism.
Definition surface {A:Set} k q (xs:list(term symbol A)) o:=match pending q,xs with
 |true,x::tail=>equation x(node(Desk k q)(tail++[o]))|_,_=>equation(node Pulse[])(node(Desk k q)(xs++[o]))end.
Lemma exposed_frame {A:Set} k s(f:nat->term symbol A)o:frame f(running k s)o=surface k(site s)(map(cells f)(roots s))o.
Proof. unfold frame,surface;destruct(pending(site s)),(roots s);reflexivity. Qed.
Lemma surface_map {A B:Set} k q xs o(f:A->term symbol B):
 sub_graph f(surface k q xs o)=surface k q(map(sub_term f)xs)(sub_term f o).
Proof. unfold surface;destruct(pending q),xs;cbn [map sub_graph sub_term];rewrite ?map_app;reflexivity. Qed.
Definition instance env s:=match s with running k p=>running k(substitute env p)|finished p=>finished(plug env p)|stopped=>stopped end.
Lemma same_site env s:site(substitute env s)=site s.
Proof. destruct s;cbn [site substitute];now rewrite ?length_map. Qed.
Lemma output_map {A B:Set} t(f:nat->term symbol A)o(g:A->term symbol B):
 sub_graph g(frame f t o)=frame(fun i=>sub_term g(f i))t(sub_term g o).
Proof. destruct t as [k p|x|];[rewrite !exposed_frame,surface_map,map_map;f_equal;apply map_ext;intro x;apply PRAMPortData.mapped|
 unfold frame,cells;cbn [sub_graph sub_term map];rewrite PRAMPortData.mapped;reflexivity|reflexivity]. Qed.
Lemma output_plug {A:Set} t env(f:nat->term symbol A)o:
 frame f(instance env t)o=frame(fun i=>cells f(nth i env Nil))t o.
Proof. destruct t as [k p|x|];[cbn [instance];rewrite !exposed_frame,same_site,root_map,map_map;f_equal;apply map_ext;intro x;apply PRAMPortData.glued|
 unfold instance,frame,cells;rewrite PRAMPortData.glued;reflexivity|reflexivity]. Qed.
Lemma output_agree {A:Set} t(f g:nat->term symbol A)o:(forall i,In i(envelope t)->f i=g i)->frame f t o=frame g t o.
Proof. intro H;destruct t as [k p|x|];[rewrite !exposed_frame;f_equal;apply map_ext_in;intros x I;apply PRAMPortData.agreement;
 intros i P;apply H,in_flat_map;exists x;auto|unfold frame,cells;rewrite(PRAMPortData.agreement _ _ _ _ H);reflexivity|reflexivity]. Qed.
Lemma loaded_slot {A:Set} (f:tree->A)(base o:A) xs i:i<length xs->nth i(map f xs++[o])base=f(nth i xs Nil).
Proof. intro I;rewrite app_nth1 by(now rewrite length_map);replace(nth i(map f xs)base)with(nth i(map f xs)(f Nil))by(apply nth_indep;now rewrite length_map);apply map_nth. Qed.
Lemma finish_slot {A:Set} (xs:list A)o d:nth(length xs)(xs++[o])d=o. Proof. rewrite app_nth2 by lia;now rewrite Nat.sub_diag. Qed.
Lemma connected {A:Set} t env(f:nat->term symbol A)o base:Permutation(envelope t)(seq 0(length env))->
 sub_graph(load base(map(cells f)env++[o]))(frame var t(var(length env)))=frame f(instance env t)o.
Proof. intro P;rewrite output_map,output_plug;cbn [sub_term];unfold load;
 assert(B:nth(length env)(map(cells f)env++[o])base=o)by(replace(length env)with(length(map(cells f)env))at 1 by(now rewrite length_map);apply finish_slot);
 rewrite B;apply output_agree;intros i I;apply loaded_slot;apply(Permutation_in _ P)in I;apply in_seq in I;lia. Qed.
Lemma input_frame {A:Set} k s h env(f:nat->term symbol A)o:capture s=Some(h,env)->
 length env=index(site s)h /\exists ch rest,env=ch++rest /\
 frame f(running k s)o=equation(node(sign h)(map(cells f)ch))(node(Desk k(site s))(map(cells f)rest++[o])).
Proof. unfold capture;destruct(slot s)as [[[x ts] vs]|]eqn:H.
 - destruct(inspect x)as [[j ch]|]eqn:T;[|discriminate];intro E;inversion E;subst;clear E.
   destruct s as [|p ps [|[|want] cs] seen [|y ys] zs| | | ];try discriminate;inversion H;subst.
   split;[rewrite !length_app;cbn [site pending length index inputs];rewrite(children _ _ _ T);lia|exists ch,(ts++vs);split;[reflexivity|]].
   rewrite exposed_frame;unfold surface;cbn [roots site pending List.app map sign];unfold cells;rewrite(PRAMPortData.seen Data _ _ _ _ T);reflexivity.
 - intro E;inversion E;subst;clear E;destruct(slot_none _ H)as [SomeHead _];split.
   + rewrite payload_length;destruct(site s);try destruct todo;reflexivity.
   + exists [],(roots s);split;[reflexivity|rewrite exposed_frame;unfold surface;now rewrite SomeHead].
Qed.
Definition direct {A:Set}:graph symbol A->graph symbol A->Prop:=PRAMActivePair.pair PRAMPortDispatch.positive PRAMPortDispatch.table.
Definition one {A:Set}:graph symbol A->graph symbol A->Prop:=fun x y=>round PRAMPortDispatch.positive PRAMPortDispatch.table x 1 y.
Local Opaque pool another installed created PRAMDispatchTemplates.table.
Lemma encountered {A:Set} h k q (first later:list(term symbol A)):encounter PRAMPortDispatch.positive PRAMPortDispatch.table
 (node(sign h)first)(node(Desk k q)later)=option_map(sub_graph(load(node(sign h)first)(first++later)))(output k q h).
Proof. destruct h;reflexivity. Qed.
Lemma interaction {A:Set} k s h env t(f:nat->term symbol A)o:In(site s)(NetDispatchSites.table(pool k))->
 capture s=Some(h,env)->next k(site s)h=Some t->direct(frame f(running k s)o)(frame f(instance env t)o).
Proof. intros Reg Cap T;destruct(input_frame k s h env f o Cap)as [N [ch [rest [DataIn Shape]]]];
 destruct(next_properties _ _ _ _ Reg T)as [Sel [L [P [_ _]]]];rewrite Shape.
 apply PRAMActivePair.couple;rewrite encountered.
 unfold output;rewrite(installed_at _ _ Reg),T;cbn [option_map];f_equal;rewrite app_assoc,<-map_app,<-DataIn,<-N;
 apply connected;now rewrite N.
Qed.
Local Transparent PRAMDispatchTemplates.table.
Lemma known stock q h:In(q,h)(PRAMDispatchTemplates.table stock)->In q(NetDispatchSites.table stock).
Proof. intros H;apply in_flat_map in H as [z [Z I]];apply in_map_iff in I as [a [E _]];inversion E;subst;exact Z. Qed.
Local Opaque PRAMDispatchTemplates.table.
Lemma ordinary_pair {A:Set}s t(f:nat->term symbol A)o:PRAMCompiledLocal.contraction s t->direct(frame f s o)(frame f t o).
Proof. intro R;destruct R as [k s h env u I Cap Eq Entry Act|x|x|x].
 - change (direct (frame f(running k s)o)(frame f(instance env(running k u))o));eapply interaction;[eapply known;exact I|exact Cap|].
   destruct s;try contradiction;destruct k;cbn [site next] in Eq|-*;now rewrite Eq.
 - change(direct (frame f(running NetDispatchCompiled.command(found x))o)
     (frame f(instance [x](running NetDispatchCompiled.command(search another(Wire 0))))o));eapply interaction with(h:=returned_roots).
   + left;reflexivity.
   + reflexivity.
   + reflexivity.
 - change(direct (frame f(running NetDispatchCompiled.command(miss x))o)
     (frame f(instance [x](running answer(search[exit_row](Wire 0))))o));eapply interaction with(h:=returned_roots).
   + right;left;reflexivity.
   + reflexivity.
   + reflexivity.
 - change(direct (frame f(running answer(found x))o)(frame f(instance [x](finished(Wire 0)))o));eapply interaction with(h:=returned_roots).
   + left;reflexivity.
   + reflexivity.
   + reflexivity.
Qed.
Lemma ordinary {A:Set}s t(f:nat->term symbol A)o:PRAMCompiledLocal.contraction s t->one(frame f s o)(frame f t o).
Proof. intro M;apply PRAMActivePair.single,ordinary_pair,M. Qed.
Lemma direct_run {A:Set} s n t(f:nat->term symbol A)o:PRAMCompiledLocal.trace s n t->
 PRAMActivePair.path PRAMPortDispatch.positive PRAMPortDispatch.table(frame f s o)n(frame f t o).
Proof. induction 1;[constructor|eapply PRAMActivePair.step;[apply ordinary_pair,H|exact IHtrace]]. Qed.
Inductive trace {A:Set}:graph symbol A->nat->graph symbol A->Prop:=
 |stay g:trace g 0 g|fire g v n o:one g v->trace v n o->trace g(S n)o.
Lemma execute {A:Set} s n t(f:nat->term symbol A)o:PRAMCompiledLocal.trace s n t->trace(frame f s o)n(frame f t o).
Proof. induction 1;[constructor|eapply fire;[apply ordinary;exact H|exact IHtrace]]. Qed.
Theorem compile {A:Set} ports extra cs h w(f:nat->term symbol A)o:Forall(fun c=>destination c<ports)cs->exists n,
 trace(frame f(initial(port_node ports)(port_node extra)(commands cs))o)n(frame f(finished(encode(NetInput.application ports h extra w cs 334)))o) /\
 n<=cost*(extra+ports+8+((ports+3)^2+20)*NetWords.agents(commands cs)).
Proof. intro D;destruct(PRAMCompiledLocal.application ports extra cs h w D)as [n [T B]];exists n;split;[apply execute,T|exact B]. Qed.
