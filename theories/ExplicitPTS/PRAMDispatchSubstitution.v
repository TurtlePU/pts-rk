From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetNativeRules NetDispatcher NetProbeRollback NetProbeRules NetOutputRule NetDispatchSites
 PRAMPatternRules PRAMPatternSelection.
Import ListNotations.
Definition roots s:=match s with search _ x|found x|miss x=>[x]
 |checking _ _ _ _ ts vs|retreat _ _ ts vs=>ts++vs end.
Definition substitute env s:=let put:=map(plug env)in match s with
 |search ps x=>search ps(plug env x)|found x=>found(plug env x)|miss x=>miss(plug env x)
 |checking p ps cs seen ts vs=>checking p ps cs seen(put ts)(put vs)
 |retreat ps seen ts vs=>retreat ps seen(put ts)(put vs)end.
Definition head_ready s:=match s with checking _ _ (test _::_) _ (x::_) _=>exists h ch,inspect x=Some(h,ch)|_=>True end.
Lemma root_map env s:roots(substitute env s)=map(plug env)(roots s).
Proof. destruct s;cbn [roots substitute map];now rewrite ?map_app. Qed.
Lemma inspect_plug env x h ch:inspect x=Some(h,ch)->inspect(plug env x)=Some(h,map(plug env)ch).
Proof. destruct x;cbn [inspect];intro H;try discriminate;inversion H;reflexivity. Qed.
Lemma probe_plug env i ts vs:
 (match i,ts with test _,x::_=>exists h ch,inspect x=Some(h,ch)|_,_=>True end)->
 probe_step i(map(plug env)ts)(map(plug env)vs)=option_map(NetProbeRules.put env)(probe_step i ts vs).
Proof. destruct i as [|h],ts as [|x xs];try(intros _;reflexivity);intros [k[ch E]];cbn [probe_step map];rewrite E,(inspect_plug _ _ _ _ E);
 destruct(heq h k);[unfold NetProbeRules.put;cbn [option_map fst snd];now rewrite map_app|reflexivity]. Qed.
Lemma rebuild_plug env h ts:rebuild h(map(plug env)ts)=option_map(fun q=>(plug env(fst q),map(plug env)(snd q)))(rebuild h ts).
Proof. destruct h;repeat match goal with |-context [rebuild _ ?xs]=>cbn [rebuild map] end;
 repeat match goal with |-context [match map _ ?xs with _=>_ end]=>is_var xs;destruct xs;cbn [map] end;reflexivity. Qed.
Lemma undo_plug env i ts vs:undo i(map(plug env)ts)(map(plug env)vs)=option_map(NetProbeRules.put env)(undo i ts vs).
Proof. destruct i as [|h];[destruct vs;reflexivity|cbn [undo];rewrite rebuild_plug;destruct(rebuild h ts)as [[x xs]|];reflexivity]. Qed.
Theorem natural env s:head_ready s->step(substitute env s)=substitute env(step s).
Proof.
 destruct s as [ps x|p ps code seen ts vs|ps seen ts vs|x|x];try(intros _;reflexivity).
 - destruct ps;reflexivity.
 - destruct code as [|i rest];[intros _;destruct ts;cbn [substitute step map];[rewrite NetOutputRule.natural,map_rev;reflexivity|reflexivity]|].
   intro Ready;cbn [substitute step];rewrite(probe_plug env i ts vs Ready);destruct(probe_step i ts vs)as [[a b]|];reflexivity.
 - intros _;destruct seen as [|i prev];[destruct ts as [|x [|y ys]],vs;reflexivity|].
   cbn [substitute step];rewrite undo_plug;destruct(undo i ts vs)as [[a b]|];reflexivity.
Qed.
Definition exact_ports s:=match s with checking p _ [] _ [] vs=>length vs=length(wires(fst p))|_=>True end.
Definition stock_ok s:=match s with checking p _ _ _ _ _=>PRAMPatternRules.linear p|_=>True end.
Lemma valid_ports stock s:valid stock s->exact_ports s.
Proof. destruct s as [|p ps [|i cs] seen [|x xs] vs| | | ];try solve[cbn;auto];intros [_ [_ [E [x W]]]];rewrite app_nil_r in E;apply count_fields in W;rewrite <-E,fields_length in W;cbn [length] in W;cbn [exact_ports];lia. Qed.
Lemma valid_stock stock s:Forall PRAMPatternRules.linear stock->valid stock s->stock_ok s.
Proof. destruct s;try solve[cbn;auto];intros L [P _];exact(proj1(Forall_forall _ _)L p P). Qed.
Definition edges s:=flat_map wires(roots s).
Lemma fill_edges p vs:PRAMPatternRules.linear p->length vs=length(wires(fst p))->
 Permutation(wires(fill(wires(fst p))(rev vs)(snd p)))(flat_map wires vs).
Proof. intros [P N] Size;rewrite output_edges;set(keys:=wires(fst p))in *.
 eapply Permutation_trans with(l':=flat_map wires(map(fun i=>grab i keys(rev vs))keys));
 [apply Permutation_flat_map,Permutation_map,Permutation_sym,P|].
 rewrite gathers;[apply Permutation_flat_map,Permutation_sym,Permutation_rev|exact N|rewrite length_rev;lia]. Qed.
Lemma inspect_edges x h ch:inspect x=Some(h,ch)->wires x=flat_map wires ch.
Proof. destruct x;cbn [inspect];intro H;try discriminate;inversion H;cbn [flat_map wires];now rewrite ?app_nil_r. Qed.
Lemma probe_edges i ts vs a b:probe_step i ts vs=Some(a,b)->
 Permutation(flat_map wires(a++b))(flat_map wires(ts++vs)).
Proof.
 destruct i as [|h],ts as [|x xs];try discriminate;cbn [probe_step].
 - intro H;inversion H;subst;apply Permutation_flat_map,Permutation_sym,Permutation_middle.
 - destruct(inspect x)as [[k ch]|]eqn:E;[|discriminate];destruct(heq h k);[|discriminate];intro H;inversion H;subst;
   rewrite <-app_assoc,flat_map_app;cbn [List.app flat_map];rewrite(inspect_edges _ _ _ E);apply Permutation_refl.
Qed.
Lemma undo_edges i ts vs a b:undo i ts vs=Some(a,b)->
 Permutation(flat_map wires(a++b))(flat_map wires(ts++vs)).
Proof. destruct i as [|h];cbn [undo].
 - destruct vs as [|x xs];[discriminate|];intro E;inversion E;subst;apply Permutation_flat_map,Permutation_middle.
 - destruct(rebuild h ts)as [[x xs]|]eqn:R;[|discriminate];intro E;inversion E;subst;
   destruct(rebuilt _ _ _ _ R)as [ch [H [-> L]]];rewrite <-app_assoc,flat_map_app;cbn [List.app flat_map];rewrite(inspect_edges _ _ _ H),!flat_map_app,?app_assoc;apply Permutation_refl.
Qed.
Theorem conservation s:stock_ok s->exact_ports s->Permutation(edges(step s))(edges s).
Proof.
 destruct s as [ps x|p ps cs seen ts vs|ps seen ts vs|x|x];try solve[intros;apply Permutation_refl].
 - intros;destruct ps;apply Permutation_refl.
 - intros G L;destruct cs as [|i cs];[destruct ts;[|apply Permutation_refl]|].
   + unfold edges;cbn [step roots flat_map List.app];rewrite app_nil_r;apply fill_edges;assumption.
   + cbn [step];destruct(probe_step i ts vs)as [[a b]|]eqn:P;[apply(probe_edges _ _ _ _ _ P)|apply Permutation_refl].
 - intros _ _;destruct seen as [|i seen];[destruct ts as [|x [|y ys]],vs;apply Permutation_refl|].
   cbn [step];destruct(undo i ts vs)as [[a b]|]eqn:P;[apply(undo_edges _ _ _ _ _ P)|apply Permutation_refl].
Qed.
