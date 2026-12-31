From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector RAMPortGraph.
From PTSrk.ExplicitPTS.research Require Import RadixInternKeys RadixInternTree RadixInternBank.
From PTSrk.ExplicitPTS.research Require RadixSpanWalk.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module V:=RadixSpanWalk.
Fixpoint locations f p(t:syntax):list V.span:=(digits f p,digits f(p+nodes t))::match t with
 |Atom _=>[]|Binary _ l r=>locations f(S p)l++locations f(S p+nodes l)r end.
Fixpoint offsets f p ts:=match ts with []=>[]|t::tl=>locations f p t++offsets f(p+nodes t)tl end.
Fixpoint ends f p(ts:list syntax):list(list bool):=match ts with []=>[]|t::tl=>digits f(p+nodes t)::ends f(p+nodes t)tl end.
Lemma token_count f t:forall p,length(tokens f p t)=nodes t.
Proof. induction t;intro p;[reflexivity|cbn[tokens nodes];rewrite !length_app,IHt1,IHt2;cbn;lia]. Qed.
Lemma tape_count f ts:forall p,length(forest_tokens f p ts)=count ts.
Proof. induction ts;intro p;[reflexivity|cbn[count forest_tokens];rewrite length_app,IHts,token_count;lia]. Qed.
Theorem walk_tree {A:Set} f t:forall p xs stk acc(o:term V.label A),exists d,W.path V.pos V.table
 (V.state(tokens f p t++xs)(digits f(p+nodes t))stk acc o)d d
 (V.state xs(digits f p)(digits f(p+nodes t)::stk)(locations f p t++acc)(V.pending(tokens f p t)o)) /\ d<=(8*f+13)*nodes t.
Proof. induction t as[op|op l IL r IR];intros p xs stk acc o.
 - destruct(@V.atom A op(digits f p)xs(digits f(p+nodes(Atom op)))stk acc o)as[d[P C0]];
   exists d;split;[exact P|rewrite !digits_length in C0;cbn[nodes];lia].
 - set(mid:=S p+nodes l);set(last:=p+nodes(Binary op l r));set(top:=S.Token true op(digits f p));set(tail:=top::xs).
   assert(End:mid+nodes r=last)by(unfold mid,last;cbn[nodes];lia).
   destruct(IR mid (tokens f(S p)l++tail)stk acc o)as[dr[R Cr]];rewrite End in R.
   set(wr:=V.pending(tokens f mid r)o).
   destruct(IL(S p)tail(digits f last::stk)(locations f mid r++acc)wr)as[dl[L Cl]];fold mid in L.
   set(wl:=V.pending(tokens f(S p)l)wr).
   destruct(@V.binary A op(digits f p)xs(digits f(S p))(digits f mid)(digits f last)stk
       (locations f(S p)l++locations f mid r++acc)wl)as[db[Body Cb]].
   exists(dr+(dl+db));split.
   + cbn[tokens locations];fold mid last top;rewrite !V.pending_app,<-!app_assoc;cbn[List.app];fold tail wr wl.
     eapply W.link;[exact R|];eapply W.link;[exact L|rewrite <-app_assoc;exact Body].
   + rewrite !digits_length in Cb;cbn[nodes];nia.
Qed.
Theorem walk_forest {A:Set} f ts:forall p xs stk acc(o:term V.label A),exists d,W.path V.pos V.table
 (V.state(forest_tokens f p ts++xs)(digits f(p+count ts))stk acc o)d d
 (V.state xs(digits f p)(ends f p ts++stk)(offsets f p ts++acc)(V.pending(forest_tokens f p ts)o)) /\ d<=(8*f+13)*count ts.
Proof. induction ts as[|t ts IH];intros p xs stk acc o.
 - exists 0;cbn[count];rewrite Nat.add_0_r;split;[constructor|lia].
 - destruct(IH(p+nodes t)(tokens f p t++xs)stk acc o)as[dt[Rest Ct]].
   destruct(@walk_tree A f t p xs(ends f(p+nodes t)ts++stk)(offsets f(p+nodes t)ts++acc)(V.pending(forest_tokens f(p+nodes t)ts)o))
    as[dh[Root Ch]].
   exists(dt+dh);split.
   + cbn[count forest_tokens offsets ends];rewrite Nat.add_assoc,V.pending_app,<-!app_assoc;cbn[List.app];
     eapply W.link;[exact Rest|exact Root].
   + cbn[count];nia.
Qed.
Definition run {A:Set} f ts(o:term V.label A):=V.state(forest_tokens f 0 ts)(digits f(count ts))[][]o.
Definition out {A:Set} f ts(o:term V.label A):=V.output(forest_tokens f 0 ts)(digits f 0)(ends f 0 ts)(offsets f 0 ts)o.
Theorem intervals {A:Set} f ts(o:term V.label A):exists d,W.path V.pos V.table(run f ts o)d d(out f ts o) /\ d<=(8*f+14)*count ts+1.
Proof. destruct(@walk_forest A f ts 0 [][][]o)as[d[P C0]];rewrite !app_nil_r in P.
 eexists;split;[eapply W.link;[exact P|];eapply W.link;[apply W.one,W.firing;reflexivity|]|].
 - pose proof(@V.rebuild A(forest_tokens f 0 ts)[](digits f 0)(ends f 0 ts)(offsets f 0 ts)o)as Back;rewrite app_nil_r in Back;exact Back.
 - rewrite tape_count;nia.
Qed.
Print Assumptions intervals.
