From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMDeclarations RAMScopeLanes
 CompactMachine CompactScope CompactRecords RecordRequests FileBindings.
From PTSrk.ExplicitPTS.research Require RadixRAMEvents RadixRAMScopeRun.
Import ListNotations.
Set Implicit Arguments.
Module E:=RadixRAMEvents. Module F:=RadixRAMScopeRun. Module P:=E.P.
Definition context(ds:list nat):=rev(map S ds).
Lemma extends ds p:context(p::ds)=context ds++[S p]. Proof. reflexivity. Qed.
Lemma lookup ds k:F.at_level(context ds)k=option_map S(nth_error ds k).
Proof.
 revert k;induction ds as[|a ds IH];intro k;[destruct k;reflexivity|];rewrite extends;unfold F.at_level;rewrite length_app;cbn[length].
 destruct k as[|k].
 - replace(length(context ds)+1-1)with(length(context ds))by lia;rewrite (proj2(Nat.ltb_lt 0 (length(context ds)+1))ltac:(lia)),nth_error_app2 by lia;now rewrite Nat.sub_diag.
 - destruct(Nat.ltb_spec k(length ds))as[L|L];unfold context in *;rewrite length_rev,length_map;
   [rewrite(proj2(Nat.ltb_lt (S k)(length ds+1))ltac:(lia));rewrite nth_error_app1 by(rewrite length_rev,length_map;lia)|rewrite(proj2(Nat.ltb_ge (S k)(length ds+1))ltac:(lia));cbn[nth_error];rewrite(proj2(nth_error_None ds k)ltac:(lia));reflexivity].
   specialize(IH k);unfold F.at_level in IH;rewrite length_rev,length_map,(proj2(Nat.ltb_lt _ _)L)in IH.
   replace(length ds+1-S(S k))with(length ds-S k)by lia;exact IH.
Qed.
Definition correct xs (f:F.fact nat):Prop:=match f with
 |F.Bound p sh d=>exists k,tag_at xs p=Some(eVar k)/\k<levels binding xs p/\sh=S k/\d=S(binder xs p k)
 |F.Missing p=>exists k,tag_at xs p=Some(eVar k)/\levels binding xs p<=k
 |F.Foreign p j dep=>tag_at xs p=Some(eGlobal j)/\dep=levels binding xs p
 |F.Plain k p a=>exists t,tag_at xs p=Some t/\P.classify t=k/\E.arg_of t=a/\k<>P.LocalVar/\k<>P.GlobalVar end.
Definition own ds h:=F.row_value ds (E.pc h)(E.offset h)(E.arg_of(top(E.syntax h))).
Fixpoint rows ds t:list(F.fact nat):=match t with E.Atom h=>[own ds h]|E.One h l=>rows ds l++[own ds h]
 |E.Two h l r=>rows ds l++rows(if E.binds(E.pc h)then ds++[E.offset(E.root l)]else ds)r++[own ds h]end.
Lemma annotate_events t:forall ds tail,F.annotate ds(E.events t++tail)=let '(d,fs):=F.annotate ds tail in(d,rows ds t++fs).
Proof. induction t as[s|s l IH|s l IH r JH];intros ds tail;cbn[E.events rows].
 - unfold own,E.action;cbn[List.app F.annotate];destruct(F.annotate ds tail);reflexivity.
 - rewrite <-app_assoc,IH;unfold own,E.action;cbn[List.app F.annotate];destruct(F.annotate ds tail);cbn[List.app];now rewrite <-app_assoc.
 - rewrite <-app_assoc,IH;destruct(E.binds(E.pc s));cbn[List.app F.annotate];rewrite <-app_assoc,JH;unfold own,E.action;cbn[List.app F.annotate].
   + rewrite removelast_app by discriminate;cbn[removelast];rewrite app_nil_r;destruct(F.annotate ds tail);now rewrite <-!app_assoc.
   + destruct(F.annotate ds tail);now rewrite <-!app_assoc. Qed.
Lemma site xs env p x:placed xs p x->slots xs p env->correct xs(own(context env)(E.Site p x)).
Proof.
 intros X Env;pose proof(@known_tag xs p x X)as Hd;pose proof(slot_depth xs p env Env)as Dp;assert(L:length(context env)=length env)by(unfold context;now rewrite length_rev,length_map).
 assert(Inp:p<length xs)by(pose proof(@located_size _ _ _ X);pose proof(nonempty_size x);lia).
 unfold own,E.pc;cbn[E.syntax E.offset];destruct(top x)eqn:Tp;cbn[P.classify E.arg_of F.row_value].
 all:try solve[cbn[correct];eexists;split;[exact Hd|];repeat split;congruence].
 - rewrite lookup;match type of Hd with _=Some(eVar ?k)=>rename k into key end;destruct(nth_error env key)as[b|]eqn:N;cbn[option_map correct];exists key;split;try exact Hd.
   + replace(levels binding xs p)with(length env)by congruence;split;[apply nth_error_Some;congruence|];split;[reflexivity|];now rewrite(proj1(lookup_slot xs p env key b Env N Inp)).
   + apply nth_error_None in N;lia.
 - cbn[correct];split;[exact Hd|lia]. Qed.
Lemma code_rows xs:framed_region xs->forall c p env,placed xs p(proof_node c)->slots xs p env->Forall(correct xs)(rows(context env)(E.code_plan xs p c)).
Proof.
 intros Fr;induction c;intros p env X Env.
 all:assert(Field:forall i y,nth_error(children_of(proof_node ltac:(match type of X with placed _ _ (proof_node ?c)=>exact c end)))i=Some y->placed xs(child xs p i)y)by(intros;eapply located_child;[exact X|eassumption]).
 all:pose proof(@slot_child xs p _ 0 env Fr(proj2(proof_form _))X Env)as S0;
 pose proof(@slot_child xs p _ 1 env Fr(proj2(proof_form _))X Env)as S1;
 pose proof(@slot_child xs p _ 2 env Fr(proj2(proof_form _))X Env)as S2;
 pose proof(@slot_child xs p _ 3 env Fr(proj2(proof_form _))X Env)as S3.
 all:repeat match goal with W:?i<length(children_of _)->_ |- _=>first[specialize(W ltac:(cbn[proof_node children_of length];lia))|clear W]end.
 all:cbn[increment top proof_node Nat.b2n Nat.eqb Nat.ltb]in S0,S1,S2,S3||idtac.
 all:repeat match goal with W:slots _ _ (if _ then _ else _)|-_=>cbn[top proof_node increment Nat.eqb Nat.b2n Nat.ltb]in W end.
 all:cbn[E.code_plan rows];rewrite ?E.code_root;cbn[E.offset E.pc E.syntax P.classify top proof_node E.binds];rewrite ?Forall_app,?Forall_app,?Forall_app.
 all:try solve[constructor;[apply site;assumption|constructor]].
 all:repeat split;try solve[constructor;[apply site;assumption|constructor]].
 all:try change(context env++[child xs p 0])with(context(p::env)).
 all:first[apply IHc1|apply IHc2|apply IHc];[apply Field;reflexivity|eassumption].
Qed.
Lemma file_rows xs:framed_region xs->forall f p,placed xs p(library_node f)->slots xs p []->Forall(correct xs)(rows[](E.file_plan xs p f)).
Proof.
 intros Fr;induction f as[|f IH c T];intros p X En;cbn[E.file_plan rows];[constructor;[apply(@site xs[]);assumption|constructor]|].
 cbn[E.pc E.syntax P.classify top library_node E.binds];rewrite !Forall_app;split;[|split;[|constructor;[apply(@site xs[]);assumption|constructor]]].
 - apply IH;[eapply located_child;[exact X|reflexivity]|];apply(@slot_child xs p _ 0 [] Fr(proj2(file_form _))X En);cbn;lia.
 - apply(@code_rows xs Fr c _ []);[eapply located_child;[exact X|reflexivity]|];apply(@slot_child xs p _ 1 [] Fr(proj2(file_form _))X En);cbn;lia.
Qed.
Theorem file_agreement xs f:framed_region xs->placed xs 0(library_node f)->Forall(correct xs)(F.file_facts xs 0 f).
Proof. intros Fr X;unfold F.file_facts;pose proof(@annotate_events(E.file_plan xs 0 f)[][])as E0;rewrite app_nil_r in E0;cbn[F.annotate]in E0;rewrite app_nil_r in E0;rewrite E0;cbn[snd];apply file_rows;[exact Fr|exact X|constructor]. Qed.
Print Assumptions file_agreement.
