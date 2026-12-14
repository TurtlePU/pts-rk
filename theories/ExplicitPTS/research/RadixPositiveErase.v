From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixScatterNextLinearTrace.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module U:=RadixScatterNextLinearTrace.
Inductive op:Set:=Erase|Done|Pending.
Definition polarity c:=match c with Done=>true|_=>false end.
Definition arity c:=match c with Erase=>1|Done=>0|Pending=>2 end.
Section Terms.
Context {T:Set}(tag:op->T).
Definition opterm {A:Set} c(ts:list(term T A)):=node(tag c)ts.
Fixpoint queue {A:Set}(xs:list(term T A))(o:term T A):term T A:=match xs with []=>o|x::ys=>opterm Pending[x;queue ys o]end.
Definition erase {A:Set}(x o:term T A):=equation x(opterm Erase[o]).
Definition ran {A:Set}(o:term T A):=equation(opterm Done[])o.
Definition batch {A:Set}xs(o:term T A):=ran(queue xs o).
Definition template n:=batch(map (@var T nat)(seq 0 n))(var n).
Definition restart:graph T nat:=erase(var 0)(var 1).
Lemma sub_queue {A B:Set}(s:A->term T B)xs(o:term T A):sub_term s(queue xs o)=queue(map(sub_term s)xs)(sub_term s o).
Proof. induction xs;[reflexivity|cbn [queue opterm sub_term map];now rewrite IHxs]. Qed.
Lemma original {A:Set}(base:term T A)xs o:map(load base(xs++[o]))(seq 0(length xs))=xs.
Proof. induction xs;[reflexivity|cbn [length seq app map];f_equal;rewrite <-seq_shift,map_map;exact IHxs]. Qed.
Lemma instantiate {A:Set}x xs(o:term T A):sub_graph(load x(xs++[o]))(template(length xs))=batch xs o.
Proof. unfold template,batch,ran;cbn [sub_graph sub_term map opterm];rewrite sub_queue,map_map;change(equation(opterm Done[])(queue(map(load x(xs++[o]))(seq 0(length xs)))(load x(xs++[o])(length xs)))=ran(queue xs o));rewrite original;unfold load;rewrite app_nth2 by lia;now rewrite Nat.sub_diag. Qed.
Lemma boundary js n: names(queue(map (@var T nat)js)(var n))=js++[n].
Proof. induction js;[reflexivity|cbn [map queue opterm names flat_map app];rewrite app_nil_r,IHjs;reflexivity]. Qed.
Lemma tree_size js n:agents(queue(map(@var T nat)js)(var n))=length js.
Proof. induction js;[reflexivity|cbn [map queue opterm agents fold_right length];rewrite Nat.add_0_r,IHjs;reflexivity]. Qed.
Lemma tree_arity (a:T->nat):a(tag Pending)=2->forall js n,term_arity a(queue(map(@var T nat)js)(var n))=true.
Proof. intro P;induction js;intro;[reflexivity|cbn [map queue opterm term_arity length forallb];rewrite P,IHjs;reflexivity]. Qed.
Lemma template_ok (a:T->nat) lim n:(forall c,a(tag c)=arity c)->n<=lim->
 Permutation(free_names(template n))(seq 0(n+1)) /\ bound_linear(template n) /\ graph_arity a(template n)=true /\size(template n)<=S lim.
Proof. intros Eq N;unfold template,batch,ran;cbn [free_names names flat_map app opterm graph_arity term_arity length forallb size agents map fold_right].
 rewrite boundary,tree_size,length_seq,tree_arity by apply (Eq Pending);rewrite (Eq Done).
 replace(seq 0(n+1))with(seq 0 n++[n])by(rewrite seq_app;cbn[seq Nat.add];reflexivity);repeat split;try reflexivity;lia. Qed.
End Terms.
Fixpoint owned {T A:Set}(p:T->bool)(a:T->nat)cap(t:term T A):bool:=match t with var _=>false|node s xs=>p s &&(a s<=?cap)&&(length xs=?a s)&&forallb(owned p a cap)xs end.
Lemma relabel_owned {S T A:Set}(i:S->T)(p:S->bool)(pt:T->bool)(a:S->nat)(at_:T->nat)cap:
 (forall s,pt(i s)=p s)->(forall s,at_(i s)=a s)->forall t:term S A,owned pt at_ cap(rename i t)=owned p a cap t.
Proof. intros P Ar t;induction t using terms;[reflexivity|cbn[rename owned];rewrite P,Ar,length_map;f_equal;induction H;cbn;congruence]. Qed.
Section Execution.
Context {T:Set}(tag:op->T)(p:T->bool)(a:T->nat)(tab:T->T->option(graph@{Set Set Set Set} T nat))(cap:nat).
Hypotheses (polar:forall c,p(tag c)=polarity c)
 (collect:forall s,p s=true->a s<=cap->tab s(tag Erase)=Some(template tag(a s)))
 (resume:tab(tag Done)(tag Pending)=Some(restart tag)).
Local Abbreviation run:=(U.line p tab).
Lemma enter {A:Set}s xs(o:term T A):p s=true->a s<=cap->length xs=a s->
 encounter p tab(node s xs)(opterm tag Erase[o])=Some(batch tag xs o).
Proof. intros P C W;unfold opterm;cbn [encounter];rewrite P,(polar Erase),(@collect s P C),<-W;cbn [option_map];apply f_equal,instantiate. Qed.
Lemma later {A:Set}(x o:term T A):run(ran tag(opterm tag Pending[x;o]))1(erase tag x o).
Proof. apply U.once;unfold ran,opterm;cbn [encounter];rewrite !polar,resume;reflexivity. Qed.
Theorem reclaim {A:Set}(x:term T A):owned p a cap x=true->forall(o:term T A),exists steps,run(erase tag x o)steps(ran tag o) /\ S steps=2*agents x.
Proof. induction x using terms;[discriminate|];cbn [owned];rewrite !andb_true_iff,Nat.leb_le,Nat.eqb_eq;intros [[[P C] L] All] o.
 assert(Loop:forall xs:list(term T A),Forall(fun z=>owned p a cap z=true->forall o,exists steps,run(erase tag z o)steps(ran tag o)/\S steps=2*agents z)xs->
 forallb(owned p a cap)xs=true->exists n,run(batch tag xs o)n(ran tag o) /\ n=2*fold_right Nat.add 0(map agents xs)).
 { intros ys;induction 1;intro F;[exists 0;split;[constructor|reflexivity]|];apply andb_true_iff in F as[V Rest];destruct(IHForall Rest)as[m[After M]];destruct(H0 V(queue tag l o))as[d[One D]];
   exists(S(d+m));split;[eapply U.join with(n:=1);[apply later|];eapply U.join;[exact One|exact After]|cbn [map fold_right];lia]. }
 destruct(Loop _ H All)as[n[Run Size]];exists(S n);split;[eapply U.fire;[apply enter;assumption|exact Run]|cbn [agents];lia]. Qed.
Theorem retire {A:Set}xs(o:term T A):forallb(owned p a cap)xs=true->exists steps,
 run(batch tag xs o)steps(ran tag o) /\steps=2*fold_right Nat.add 0(map agents xs).
Proof. induction xs;intro F;[exists 0;split;[constructor|reflexivity]|];apply andb_true_iff in F as[X Xs];destruct(IHxs Xs)as[n[Next N]];destruct(reclaim _ X(queue tag xs o))as[q[First Q]].
 exists(S(q+n));split;[eapply U.join with(n:=1);[apply later|];eapply U.join;[exact First|exact Next]|cbn [map fold_right];lia]. Qed.
End Execution.
Section Host.
Context {T:Set}(p:T->bool)(a:T->nat)(tab:T->T->option(graph@{Set Set Set Set} T nat))(cap:nat).
Inductive label:Set:=Old(s:T)|Ctl(c:op).
Definition pos k:=match k with Old s=>p s|Ctl c=>polarity c end.
Definition aux k:=match k with Old s=>a s|Ctl c=>arity c end.
Definition table x y:option(graph label nat):=match y with Old n=>match x with Old o=>option_map(place Old)(tab o n)|_=>None end
 |Ctl Erase=>if pos x && (aux x<=?cap)then Some(template Ctl(aux x))else None
 |Ctl Pending=>match x with Ctl Done=>Some(restart Ctl)|_=>None end|Ctl Done=>None end.
Lemma exact_old s t:table(Old s)(Old t)=option_map(place Old)(tab s t). Proof. reflexivity. Qed.
Lemma collect_old s:pos s=true->aux s<=cap->table s(Ctl Erase)=Some(template Ctl(aux s)).
Proof. intros P C;cbn [table];now rewrite P,(proj2(Nat.leb_le _ _)C). Qed.
Lemma restart_old:table(Ctl Done)(Ctl Pending)=Some(restart Ctl). Proof. reflexivity. Qed.
Theorem signature max_rule:rules_well_formed p a tab max_rule->rules_well_formed pos aux table(Nat.max max_rule(S cap+1)).
Proof. intros Sig x [n|[| |]] g E.
 - destruct x as[s|c];try discriminate;cbn [table]in E;destruct(tab s n)as[z|]eqn:R;try discriminate;injection E as <-;
   destruct(@embedded _ _ Old p pos a aux tab max_rule s n z(fun _=>eq_refl)(fun _=>eq_refl)Sig R)as[L[N[K1[K2[K3 Z]]]]];repeat split;try assumption;lia.
 - cbn [table]in E;destruct(pos x&&(aux x<=?cap))eqn:C;try discriminate;injection E as <-;apply andb_true_iff in C as[P Size];apply Nat.leb_le in Size.
   destruct(@template_ok _ Ctl aux cap(aux x)(fun _=>eq_refl)Size)as[K1[K2[K3 Z]]];repeat split;try assumption;try reflexivity;lia.
 - discriminate.
 - destruct x as[s|[| |]];try discriminate;injection E as <-;repeat split;try reflexivity;cbn;lia. Qed.
End Host.
Print Assumptions reclaim.
Print Assumptions retire.
Print Assumptions signature.
