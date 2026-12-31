From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetDispatcher NetProbeRollback NetProbeRules PRAMPatternRules.
Import ListNotations.
Definition suffix {A}(xs ys:list A):=exists pre,ys=pre++xs.
Lemma smaller {A}(p:A) xs ys:suffix(p::xs)ys->suffix xs ys.
Proof. intros [pre ->];exists(pre++[p]);now rewrite <-app_assoc. Qed.
Lemma contained {A}(p:A) xs ys:suffix(p::xs)ys->In p ys.
Proof. intros [pre ->];apply in_or_app;right;now left. Qed.
Definition profile (p:patch) code seen ts saved:=probes(fst p)=rev seen++code /\exists x,walk[x][] (rev seen)=Some(ts,saved).
Definition valid stock s:=match s with search later _=>suffix later stock|checking p later code seen ts saved=>In p stock /\suffix later stock /\profile p code seen ts saved
 |retreat later seen ts saved=>suffix later stock /\exists p code,In p stock /\profile p code seen ts saved|_=>True end.
Lemma separate code:forall x y rest z,walk x y(code++rest)=Some z->exists t s,walk x y code=Some(t,s) /\walk t s rest=Some z.
Proof. induction code as [|i ps IH];intros x y rest z E;[exists x,y;auto|]. cbn [List.app walk] in E |- *;destruct(probe_step i x y)as [[t s]|]eqn:T;[|discriminate];apply IH,E. Qed.
Lemma progressing p i code seen ts saved u v:profile p(i::code)seen ts saved->probe_step i ts saved=Some(u,v)->profile p code(i::seen)u v.
Proof. intros [C [x X]] Go;split;[cbn [rev];rewrite <-app_assoc;exact C|exists x;cbn [rev];rewrite(followed _ _ _ _ _ X);cbn [walk];now rewrite Go]. Qed.
Lemma backing p code i seen ts saved:profile p code(i::seen)ts saved->exists u v,undo i ts saved=Some(u,v) /\profile p(i::code)seen u v.
Proof. intros [C [x X]];cbn [rev] in C,X;destruct(separate _ _ _ _ _ X)as [u [v [Earlier Last]]];cbn [walk] in Last;destruct(probe_step i u v)as [[r s]|]eqn:Tick;[|discriminate];inversion Last;subst;exists u,v;split;[now apply restores|split;[rewrite <-app_assoc in C;exact C|now exists x]]. Qed.
Lemma preserved stock s:valid stock s->valid stock(step s).
Proof. destruct s as [later x|p later code seen ts saved|later seen ts saved| | ];cbn [valid];intro H;try exact I.
 - destruct later as [|p ps];[exact I|];split;[now apply(contained p ps)|split;[now apply(smaller p ps)|split;[reflexivity|now exists x]]].
 - destruct H as [P [S Prof]];destruct code as [|i cs].
   + destruct ts as [|x ts];[exact I|];split;[exact S|exists p,[];auto].
   + cbn [step];destruct(probe_step i ts saved)as [[u v]|]eqn:T;[split;[exact P|split;[exact S|eapply progressing;eassumption]]|split;[exact S|exists p,(i::cs);auto]].
 - destruct H as [S [p [cs [P Prof]]]];destruct seen as [|i seen].
   + destruct Prof as [C [x X]];inversion X;subst;exact S.
   + destruct(backing _ _ _ _ _ _ Prof)as [u [v [Undo New]]];cbn [step];rewrite Undo;split;[exact S|exists p,(i::cs);auto]. Qed.
Lemma reached stock x n s:steps(search stock x)n s->valid stock s.
Proof. assert(V:valid stock(search stock x))by(exists [];reflexivity);generalize dependent(search stock x);intros b Good Tr;induction Tr;[exact Good|apply IHTr,preserved,Good]. Qed.
Definition max_program stock:=fold_right Nat.max 0(map(fun p:patch=>length(probes(fst p)))stock).
Lemma belongs stock p:In p stock->length(probes(fst p))<=max_program stock.
Proof. induction stock as [|q ps IH];[contradiction|];intros [<-|P];unfold max_program;cbn [map fold_right];[apply Nat.le_max_l|eapply Nat.le_trans;[apply IH,P|apply Nat.le_max_r]]. Qed.
Definition cap stock:=1+2*max_program stock.
Lemma fits stock p code seen ts saved:In p stock->profile p code seen ts saved->length ts+length saved<=cap stock.
Proof. intros P [C [x W]];apply port_bound in W;pose proof(belongs _ _ P)as B;rewrite C,length_app in B;unfold cap;cbn [length] in W;lia. Qed.
Inductive name:=launch(later:list patch)|forward(p:patch)(later:list patch)(remaining attempted:list probe)(todo saved:nat)
 |reverse(later:list patch)(attempted:list probe)(todo saved:nat)|accept|reject.
Definition site s:=match s with search later _=>launch later|checking p later cs done ts vs=>forward p later cs done(length ts)(length vs)
 |retreat later done ts vs=>reverse later done(length ts)(length vs)|found _=>accept|miss _=>reject end.
Definition cuts {A}(xs:list A):=map(fun n=>(firstn n xs,skipn n xs))(seq 0(S(length xs))).
Lemma cut_at {A}(x y:list A):In(x,y)(cuts(x++y)).
Proof. unfold cuts;apply in_map_iff;exists(length x);split;[rewrite firstn_app,skipn_app,firstn_all,skipn_all,Nat.sub_diag,app_nil_r;reflexivity|apply in_seq;rewrite length_app;lia]. Qed.
Definition tails {A}(xs:list A):=map snd(cuts xs).
Lemma listed {A}(s xs:list A):suffix s xs->In s(tails xs). Proof. intros [pre ->];unfold tails;exact(in_map snd _ _ (cut_at pre s)). Qed.
Definition arities stock:=seq 0(S(cap stock)).
Definition table stock:=accept::reject::flat_map(fun later=>launch later::flat_map(fun p=>flat_map(fun split=>
 flat_map(fun t=>flat_map(fun s=>[forward p later(snd split)(rev(fst split))t s;reverse later(rev(fst split))t s])(arities stock))(arities stock))(cuts(probes(fst p))))stock)(tails stock).
Lemma registered stock s:valid stock s->In(site s)(table stock).
Proof. unfold table;destruct s as [later x|p later cs seen ts vs|later seen ts vs| | ];cbn [site valid];intro G;try solve[left;reflexivity|right;left;reflexivity];right;right;apply in_flat_map;exists later.
 - split;[now apply listed|now left].
 - destruct G as [P [S Prof]];split;[now apply listed|right];pose proof(fits _ _ _ _ _ _ P Prof)as Bound;destruct Prof as [C X];apply in_flat_map;exists p;split;[exact P|apply in_flat_map;exists(rev seen,cs);split;[rewrite C;apply cut_at|]].
   apply in_flat_map;exists(length ts);split;[apply in_seq;lia|apply in_flat_map;exists(length vs);split;[apply in_seq;lia|cbn [snd fst];rewrite rev_involutive;now left]].
 - destruct G as [S [p [cs [P Prof]]]];split;[now apply listed|right];pose proof(fits _ _ _ _ _ _ P Prof)as Bound;destruct Prof as [C X];apply in_flat_map;exists p;split;[exact P|apply in_flat_map;exists(rev seen,cs);split;[rewrite C;apply cut_at|]].
   apply in_flat_map;exists(length ts);split;[apply in_seq;lia|apply in_flat_map;exists(length vs);split;[apply in_seq;lia|cbn [snd fst];rewrite rev_involutive;right;now left]]. Qed.
