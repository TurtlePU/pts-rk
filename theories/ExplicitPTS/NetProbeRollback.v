From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetBits PRAMPatternRules PRAMPatternSelection.
Import ListNotations.
Definition rebuild h xs:option(tree*list tree):=match h,xs with E,xs=>Some(Nil,xs)|B,xs=>Some(Blank,xs)|Digit b,x::xs=>Some(NetWords.Bit b x,xs)|L,x::xs=>Some(Leaf x,xs)
 |C,l::r::xs=>Some(Cell l r,xs)|F,l::r::xs=>Some(Fork l r,xs)|KL,l::r::xs=>Some(LeftFrame l r,xs)|KR,l::r::k::xs=>Some(RightFrame l r k,xs)|KD,t::xs=>Some(LastFrame t,xs)|_,_=>None end.
Lemma reassembled t h ch:inspect t=Some(h,ch)->forall rest,rebuild h(ch++rest)=Some(t,rest).
Proof. destruct t;cbn [inspect];intros H rest;try discriminate;inversion H;reflexivity. Qed.
Definition undo p todo saved:=match p with hold=>match saved with x::xs=>Some(x::todo,xs)|[]=>None end
 |test h=>match rebuild h todo with Some(t,rest)=>Some(t::rest,saved)|None=>None end end.
Lemma restores p todo saved rest fields:probe_step p todo saved=Some(rest,fields)->undo p rest fields=Some(todo,saved).
Proof. destruct todo as [|x xs];[discriminate|];destruct p as [|h];cbn [probe_step];[intros H;inversion H;reflexivity|].
 destruct(inspect x)as [[k ch]|]eqn:C;[|discriminate];destruct(heq h k)as [->|];[|discriminate];intro H;inversion H;subst;unfold undo;now rewrite(reassembled _ _ _ C). Qed.
Fixpoint rollback rev_code todo saved:=match rev_code with []=>Some(todo,saved)|i::ps=>match undo i todo saved with Some(t,s)=>rollback ps t s|None=>None end end.
Lemma retrace code:forall x y u v,walk x y code=Some(u,v)->forall previous,rollback(rev code++previous)u v=rollback previous x y.
Proof. induction code as [|p ps IH];intros x y u v E old;[inversion E;reflexivity|]. cbn [walk] in E;destruct(probe_step p x y)as [[s t]|]eqn:P;[|discriminate];cbn [rev];rewrite <-app_assoc;cbn [List.app];rewrite(IH _ _ _ _ E);cbn [rollback];now rewrite(restores _ _ _ _ _ P). Qed.
Lemma injective code x y u v t s:walk x y code=Some(t,s)->walk u v code=Some(t,s)->x=u /\y=v.
Proof. intros L R;pose proof(retrace _ _ _ _ _ L [])as A;pose proof(retrace _ _ _ _ _ R [])as B;cbn [rollback] in *;congruence || (rewrite A in B;inversion B;auto). Qed.
Definition holds:=fold_right(fun p n=>match p with hold=>S n|_=>n end)0.
Lemma count_fields code x y u v:walk x y code=Some(u,v)->length v=holds code+length y.
Proof. revert x y;induction code as [|p ps IH];intros x y E;[inversion E;reflexivity|];cbn [walk] in E;destruct x as [|z xs];[discriminate|];destruct p as [|h];cbn [probe_step] in E.
 - specialize(IH _ _ E);cbn [holds fold_right length] in *;lia.
 - destruct(inspect z)as [[k ch]|];[|discriminate];destruct(heq h k);[|discriminate];now apply(IH _ _ E). Qed.
Lemma fields_length p:holds(probes p)=length(wires p).
Proof. pose proof(collect p [] [] [])as P;rewrite app_nil_r in P;pose proof(count_fields _ _ _ _ _ P)as F;rewrite rev_length,length_map in F;cbn [length] in F;lia. Qed.
Fixpoint set_field i (v:tree) env:=match i,env with 0,[]=>[v]|0,_::xs=>v::xs|S j,[]=>Nil::set_field j v []|S j,x::xs=>x::set_field j v xs end.
Lemma assigned i v env:slot_value(set_field i v env)i=v. Proof. unfold slot_value;revert env;induction i;intros [];cbn [set_field nth];auto. Qed.
Lemma other i j v env:i<>j->slot_value(set_field i v env)j=slot_value env j.
Proof. unfold slot_value;revert j env;induction i as [|i IH];intros [] [] H;cbn [set_field nth];try contradiction;try reflexivity;try(rewrite IH by lia);try destruct j;try destruct n;reflexivity. Qed.
Lemma environment keys:NoDup keys->forall vs:list tree,length vs=length keys->exists env,map(slot_value env)keys=vs.
Proof. induction 1 as [|i ks Fresh Nd IH];intros [|x xs] L;try discriminate;[exists [];reflexivity|].
 injection L as L;destruct(IH _ L)as [env A];exists(set_field i x env);cbn [map];rewrite assigned;f_equal;rewrite <-A;apply map_ext_in;intros j J;apply other;congruence. Qed.
Theorem choose_sound p x y:linear p->choose p x=Some y->realizes p x y.
Proof. destruct p as [l r];intros [Perm N] E;cbn [fst snd] in Perm,N;unfold choose in E;destruct(walk[x][] (probes l))as [[todo saved]|]eqn:T;[|discriminate];destruct todo;[|discriminate];inversion E;subst y;clear E;
 pose proof(count_fields _ _ _ _ _ T)as Len;rewrite fields_length in Len;cbn [length] in Len;destruct(environment _ N (rev saved) ltac:(rewrite rev_length;lia))as [env W];
 pose proof(collect l env [] [])as C;change(map(fun j=>nth j env Nil)(wires l))with(map(slot_value env)(wires l))in C;rewrite W,rev_involutive,app_nil_r in C;destruct(injective _ _ _ _ _ _ _ T C)as [Inp _];injection Inp as I;
 exists env;split;[symmetry;exact I|symmetry;rewrite <-W;apply fill_agrees;intros j J;eapply Permutation_in;[apply Permutation_sym,Perm|exact J]]. Qed.
