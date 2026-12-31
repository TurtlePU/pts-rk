From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetControl NetExchange NetGates NetNativeRules NetPortSymbols NetPortNative NetPortActions PRAMPortData RAMPortGraph RAMPortAlgebra RAMPortInjection RAMPortBox RAMPortForeign RAMScalarRules RAMScalarEngine RAMPortScalar.
Import ListNotations.
Set Universe Polymorphism.
Lemma transferred {A:Set}(f:nat->RAMPortGraph.term RAMPortScalar.symbol A)o x:
 sub_term(ports f o)(rename Core(cell(fun j=>var(Some j))x))=datum f x.
Proof. unfold datum,data;induction x;cbn [ports cell PRAMPortData.datum rename sub_term map];congruence. Qed.
Lemma installed_work {A:Set}(f:nat->RAMPortGraph.term RAMPortScalar.symbol A)p x o:
 open_region Core f(work p x)o=run_job f p x o.
Proof. unfold open_region,body;destruct p;cbn [work RAMScalarKernel.duplicate NetGates.cell_operation NetPortNative.drawing place sub_graph sub_term rename map List.app NetPortSymbols.label post_slots ports run_job];now rewrite transferred. Qed.
Lemma executed {A:Set}(f:nat->RAMPortGraph.term RAMPortScalar.symbol A)g o:image f(route g)o=action f g o.
Proof. destruct g as [c x xs|p xs];[reflexivity|];destruct p;destruct xs as [|x [|y [|z zs]]];try reflexivity;
 destruct p;cbn [action route work attach image RAMScalarKernel.duplicate NetGates.cell_operation];first [apply (installed_work f (alu op))|apply (installed_work f copy)|apply (installed_work f trim)]. Qed.
Lemma data_map {A B:Set}(f:nat->RAMPortGraph.term RAMPortScalar.symbol A)(g:A->RAMPortGraph.term RAMPortScalar.symbol B)xs:
 map(sub_term g)(map(datum f)xs)=map(datum(fun i=>sub_term g(f i)))xs.
Proof. rewrite map_map;apply map_ext;intro x;apply PRAMPortData.mapped. Qed.
Lemma put_data {A:Set}(f:nat->RAMPortGraph.term RAMPortScalar.symbol A)env xs:
 map(datum f)(map(plug env)xs)=map(datum(fun i=>datum f(nth i env Nil)))xs.
Proof. rewrite map_map;apply map_ext;intro x;apply PRAMPortData.glued. Qed.
Lemma action_sub {A B:Set}(f:nat->RAMPortGraph.term RAMPortScalar.symbol A)(u:A->RAMPortGraph.term RAMPortScalar.symbol B)g o:
 sub_graph u(action f g o)=action(fun i=>sub_term u(f i))g(sub_term u o).
Proof. destruct g as [c x xs|p xs];[unfold action,call;cbn [sub_graph sub_term];rewrite map_app,data_map;f_equal;apply (PRAMPortData.mapped data)|].
 destruct p;try destruct p;destruct xs as [|x [|y [|z zs]]];cbn [action continuation call result run_job sub_graph sub_term map List.app];
 unfold datum;repeat rewrite (PRAMPortData.mapped data);try reflexivity;rewrite ?map_app,?map_map;cbn [sub_term map];repeat rewrite (PRAMPortData.mapped data);try reflexivity;
 rewrite <- (map_map _ _ zs),data_map;reflexivity. Qed.
Lemma action_put {A:Set}(f:nat->RAMPortGraph.term RAMPortScalar.symbol A)env g o:
 action f(plug_net env g)o=action(fun i=>datum f(nth i env Nil))g o.
Proof. destruct g as [c x xs|p xs];[unfold plug_net,action,call;rewrite put_data;f_equal;apply(PRAMPortData.glued data)|].
 destruct p;try destruct p;destruct xs as [|x [|y [|z zs]]];cbn [plug_net action continuation call result run_job map List.app];unfold datum;
 repeat rewrite (PRAMPortData.glued data);try reflexivity. all:unfold result,call,continuation;cbn [map];rewrite ?put_data;unfold datum;repeat rewrite(PRAMPortData.glued data);reflexivity. Qed.
Definition agrees {A:Set}(f g:nat->RAMPortGraph.term RAMPortScalar.symbol A)xs:=forall x,In x xs->f x=g x.
Lemma split_agree {A:Set}(f g:nat->RAMPortGraph.term RAMPortScalar.symbol A)xs ys:agrees f g(xs++ys)->agrees f g xs /\agrees f g ys.
Proof. intro H;split;intros j J;apply H,in_or_app;auto. Qed.
Lemma field_agree {A:Set}(f g:nat->RAMPortGraph.term RAMPortScalar.symbol A)xs:agrees f g(flat_map wires xs)->map(datum f)xs=map(datum g)xs.
Proof. intro H;apply map_ext_in;intros x I;apply(PRAMPortData.agreement data);intros j J;apply H,in_flat_map;exists x;auto. Qed.
Lemma action_agree {A:Set}(f g:nat->RAMPortGraph.term RAMPortScalar.symbol A)t o:agrees f g(boundary t)->action f t o=action g t o.
Proof. destruct t as [c x xs|p xs];[intro E;destruct(split_agree _ _ _ _ E)as [L R];unfold action,call;rewrite (field_agree _ _ _ R);unfold datum;rewrite (PRAMPortData.agreement data x f g L);reflexivity|].
 destruct p;try destruct p;destruct xs as [|x [|y [|z zs]]];cbn [boundary flat_map] ;intros H;try reflexivity;
 repeat match goal with H:agrees _ _ (_++_)|-_=>destruct(split_agree _ _ _ _ H)as [? ?];clear H end;
 cbn [action call run_job continuation result map List.app];unfold call,continuation,result,datum;cbn [map];
 repeat match goal with H:agrees f g(wires ?t)|-_=>rewrite ?(PRAMPortData.agreement data t f g H);clear H end;
 try reflexivity;try match goal with H:agrees f g(flat_map wires ?zs)|-_=>now rewrite(field_agree _ _ _ H)end. all:assert(E:map(PRAMPortData.datum data f)zs=map(PRAMPortData.datum data g)zs)by(apply field_agree;assumption);now rewrite E. Qed.
Lemma fill_action {A:Set}(f:nat->RAMPortGraph.term RAMPortScalar.symbol A)base xs g o:
 Permutation(boundary g)(seq 0(length xs))->sub_graph(load base(map(datum f)xs++[o]))(action var g(var(length xs)))=action f(plug_net xs g)o.
Proof. intro P;rewrite action_sub,action_put;cbn [sub_term];unfold load;
 replace(length xs)with(length(map(datum f)xs))at 1 by(now rewrite length_map);rewrite last_slot;
 apply action_agree;intros j I;apply slot;apply(Permutation_in _ P)in I;apply in_seq in I;lia. Qed.
Lemma principal_step {A:Set}(f:nat->RAMPortGraph.term RAMPortScalar.symbol A)c x xs q o:
 fire(meet c x xs)=Some q->encounter RAMPortScalar.positive RAMPortScalar.table(datum f x)(node(Action c)(map(datum f)xs++[o]))=Some(action f q o).
Proof. unfold fire;destruct(inspect x)as [[h ch]|]eqn:H;[|discriminate];destruct(length xs=?controls c)eqn:L;[|discriminate];
 destruct(RAMScalarRules.rule c h)as [r|]eqn:R;[|discriminate];intros P;inversion P;subst q;
 assert(Head:datum f x=node(data h)(map(datum f)ch))by(apply(PRAMPortData.seen data x f h ch H));rewrite Head;cbn [encounter data RAMPortScalar.positive RAMPortScalar.table NetPortNative.positive];rewrite R;
 cbn [option_map];f_equal;rewrite app_assoc,<-map_app;pose proof(proj2(NetPortActions.principal (@var NetPortSymbols.symbol nat) _ _ _ H))as K;apply Nat.eqb_eq in L;
 replace(arity h+controls c)with(length(ch++xs))by(rewrite length_app,K,L;reflexivity);apply fill_action;rewrite length_app,K,L;exact(proj1(linear_rules _ _ _ R)). Qed.
Lemma native_data {A:Set}(f:nat->A)x:rename Core(cell(fun j=>var(f j))x)=datum(fun j=>var(f j))x.
Proof. unfold datum,data;induction x;cbn [cell PRAMPortData.datum rename map];congruence. Qed.
Lemma data_bank {A:Set}(f:nat->A)xs:map(fun x=>rename Core(cell(fun j=>var(f j))x))xs=map(datum(fun j=>var(f j)))xs.
Proof. apply map_ext;apply native_data. Qed.
Lemma callback_pair {A:Set}(f:nat->RAMPortGraph.term RAMPortScalar.symbol A)r xs regs o:length xs<=2->length regs=reply_ports r->
 encounter RAMPortScalar.positive RAMPortScalar.table(node(Core(Reply(count_of(length xs))))(map(datum f)xs))(continuation f r regs o)=
 Some(call f(resume r)(packet xs)regs o).
Proof. destruct xs as [|x [|y [|z zs]]];cbn [length];try lia;intros _;destruct r;
 destruct regs as [|a [|b [|c [|d ds]]]];cbn [length reply_ports];intros Eq;try discriminate;reflexivity. Qed.
