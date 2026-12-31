From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetControl NetCircuit NetPortSymbols NetCircuitSymbols NetPortActions PRAMPortData PRAMGeneratorMachine PRAMWireControl PRAMGeneratorRules RAMGeneratorBridge RAMScalarRules RAMScalarEngine RAMPortGraph RAMPortAlgebra RAMPortGenerator RAMPortInstruction RAMPortLaunch RAMPortSites PRAMActivePair.
Import ListNotations.
Set Universe Polymorphism.
Definition host {A:Set}(f:nat->term RAMPortGenerator.symbol A)(h:head physical_machine)o:=match h with
 |PRAMWireControl.returned x=>value(datum f x)o|call p x=>RAMPortGenerator.invoke p(datum f x)o
 |circuit(Begin c x)=>equation(code f c)(node(common NetCircuitSymbols.Apply)[datum f x;node circuit_exit[o]])
 |scalar(machine_cell(meet c x xs))=>equation(datum f x)(node(scalar_action c)(map(datum f)xs++[node scalar_exit[o]]))
 |PRAMWireControl.lookup j x=>demand(seeking j)(datum f x)[]o|collect x y b=>demand collecting(datum f x)[datum f y;datum f b]o
 |rebuild x y=>demand restoring(datum f x)[datum f y]o|test p q x y=>demand(choosing p q)(datum f x)[datum f y]o
 |again p x y=>demand(iterating p)(datum f x)[datum f y]o|_=>empty end.
Definition surface {A:Set}(f:nat->term RAMPortGenerator.symbol A)(s:PRAMWireControl.state physical_machine)o:=host f(fst s)(frame_tail f(snd s)o).
Lemma output_graph {A:Set}(f:nat->term RAMPortGenerator.symbol A)n xs h o:output_head physical_machine n xs=Some h->RAMPortGenerator.start f n xs o=host f h o.
Proof. destruct n;try destruct op;destruct xs as [|x [|y [|b [|z zs]]]];intro E;inversion E;reflexivity. Qed.
Lemma focus_size x h ch:NetWords.inspect x=Some(h,ch)->length ch=arity h.
Proof. intro I;exact(proj2(NetPortActions.principal (@var NetPortSymbols.symbol nat) _ _ _ I)). Qed.
Definition gathered {A:Set}(f:nat->term RAMPortGenerator.symbol A)(r:redex)o:=demand(RAMGeneratorBridge.symbol r)(datum f(principal r))(map(datum f)(auxiliary r))(frame_tail f(tail r)o).
Lemma contract_at roots {A:Set}(f:nat->term RAMPortGenerator.symbol A)c x xs o h ch v:
 NetWords.inspect x=Some(h,ch)->length xs=inputs c->known roots c=true->PRAMGeneratorRules.installed c->PRAMGeneratorRules.rule c h=Some v->
 PRAMActivePair.pair positive(table roots)(demand c(datum f x)(map(datum f)xs)o)(launch f(apply_env(ch++xs)v)o).
Proof. intros H X K I V;apply couple;assert(N:datum f x=node(data h)(map(datum f)ch))by(apply(PRAMPortData.seen data x f h ch H));rewrite N;
 cbn [encounter data positive NetCircuitSymbols.positive NetPortNative.positive table];unfold output;rewrite K,V;cbn [option_map];f_equal;
 rewrite app_assoc,<-map_app;pose proof(focus_size _ _ _ H)as Ch;replace(arity h+inputs c)with(length(ch++xs))by(rewrite length_app;lia);
 apply fill_launch;rewrite length_app,Ch,X;exact(proj1(PRAMGeneratorRules.linear_rules _ _ _ I V)). Qed.
Lemma return_at roots {A:Set}(f:nat->term RAMPortGenerator.symbol A)c x xs o v:
 waiting c=true->peek c=false->S(length xs)=inputs c->known roots c=true->PRAMGeneratorRules.installed c->PRAMGeneratorRules.rule c E=Some v->
 PRAMActivePair.pair positive(table roots)(value(datum f x)(node(unwind c)(map(datum f)xs++[o])))(launch f(apply_env(x::xs)v)o).
Proof. intros W P X K I V;apply couple;cbn [encounter positive table];unfold resume,output;rewrite W,K,P;cbn [andb];rewrite V;cbn [option_map arity Nat.add];
 f_equal;change(sub_graph(load(node returned[datum f x])(map(datum f)(x::xs)++[o]))(launch var v(var(inputs c)))=launch f(apply_env(x::xs)v)o);
 rewrite <-X;apply fill_launch;cbn [length];rewrite X;exact(proj1(PRAMGeneratorRules.linear_rules _ _ _ I V)). Qed.
Lemma inspect_return roots {A:Set}(f:nat->term RAMPortGenerator.symbol A)c x xs o:peek c=true->length xs=inputs c->known roots c=true->
 PRAMActivePair.pair positive(table roots)(value(datum f x)(node(unwind c)(map(datum f)xs++[o])))(demand c(datum f x)(map(datum f)xs)o).
Proof. intros P L K;destruct c;try discriminate;destruct xs as [|a [|b [|d rest]]];cbn [length inputs]in L;try discriminate;
 apply couple;cbn [encounter positive table];unfold resume;rewrite K;reflexivity. Qed.
Lemma solved {A:Set}(f:nat->term RAMPortGenerator.symbol A)r t h ch v fs op args head o:
 v=(op,args,fs)->PRAMGeneratorRules.rule(RAMGeneratorBridge.symbol r)h=Some v->NetWords.inspect(principal r)=Some(h,ch)->
 output_head physical_machine op(map(plug(ch++auxiliary r))args)=Some head->t=(head,map(plug_frame(ch++auxiliary r))fs++tail r)->
 launch f(apply_env(ch++auxiliary r)v)(frame_tail f(tail r)o)=surface f t o.
Proof. intros -> V H E ->;unfold launch,apply_env,surface;cbn [fst snd];rewrite frame_cat,(output_graph f _ _ _ _ E);reflexivity. Qed.
Definition normal {A:Set}(f:nat->term RAMPortGenerator.symbol A)(s:PRAMWireControl.state physical_machine)o (r:redex):Prop:=
 surface f s o=gathered f r o.
Lemma immediate {A:Set}(f:nat->term RAMPortGenerator.symbol A)s r o:fetch s=Some r->
 normal f s o r \/exists x xs c, RAMGeneratorBridge.symbol r=c /\waiting c=true /\
 surface f s o=value(datum f x)(node(unwind c)(map(datum f)xs++[frame_tail f(tail r)o])) /\
 ((peek c=true /\ principal r=x /\ auxiliary r=xs) \/ (peek c=false /\ principal r=Nil /\ auxiliary r=x::xs)).
Proof. destruct s as [h k];destruct h as [x|p x|m|u|i x|x y b|x y|p q x y|p x y];cbn [fetch];try discriminate;try solve[intro E;inversion E;subst;left;reflexivity].
 - destruct k as [|fr k];try discriminate;destruct fr;intro E;inversion E;subst;right;repeat eexists;try reflexivity;first[left;repeat split;reflexivity|right;repeat split;reflexivity].
 - destruct p;intros E;inversion E;subst;left;reflexivity.
 Qed.
Theorem host_step roots root {A:Set}(f:nat->term RAMPortGenerator.symbol A)s r t o:In root roots->fetch s=Some r->entry_site root(RAMGeneratorBridge.symbol r)->PRAMGeneratorRules.installed(RAMGeneratorBridge.symbol r)->
 run_rule physical_machine r=Some t->exists z,1<=z<=2 /\PRAMActivePair.path positive(table roots)(surface f s o)z(surface f t o).
Proof. intros R F C I;pose proof(proj2(enabled _ _)(enumerated _ _ _ R C))as K;pose proof(selected_ports _ _ _ F)as L;
 unfold run_rule;destruct(NetWords.inspect(principal r))as [[h ch]|]eqn:H;try discriminate;destruct(PRAMGeneratorRules.rule(RAMGeneratorBridge.symbol r)h)as [[[p args]ks]|]eqn:V;try discriminate;
 destruct(output_head physical_machine p(map(plug(ch++auxiliary r))args))as [head|]eqn:E;try discriminate;intro Run;inversion Run;subst t;
 pose proof(solved f r _ h ch _ ks p args head o eq_refl V H E eq_refl)as End;rewrite <-End;
 pose proof(contract_at roots f _ _ _ (frame_tail f(tail r)o) _ _ _ H L K I V)as A0;
 destruct(immediate f _ _ o F)as [J|[x [xs [c [Id [W [J [[P [D S0]]|[P [D S0]]]]]]]]]].
 - exists 1;split;[lia|unfold normal in J;rewrite J;eapply PRAMActivePair.step;[apply A0|constructor]].
 - exists 2;split;[lia|];rewrite J;rewrite Id in *;eapply PRAMActivePair.step;[apply inspect_return;[exact P|now rewrite <-S0|exact K]|eapply PRAMActivePair.step;[unfold gathered in A0;rewrite D,S0 in A0;exact A0|rewrite S0;constructor]].
 - exists 1;split;[lia|];rewrite J;rewrite Id in *;rewrite D in H;inversion H;subst h ch;cbn [List.app];rewrite S0;eapply PRAMActivePair.step;[apply return_at;[exact W|exact P|now rewrite S0 in L|exact K|exact I|exact V]|constructor]. Qed.
