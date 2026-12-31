From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixCompactHandoffPorts RadixPositiveErase.
Set Implicit Arguments.
Set Universe Polymorphism.
Module H:=RadixCompactHandoffPorts.
Section Host.
Context {U:Set}(p:U->bool)(a:U->nat)(tab:U->U->option(graph@{Set Set Set Set} U nat)).
Variables(at_:H.shared->U)(viewU:U->option H.shared).
Hypotheses (reflected:forall k,viewU(at_ k)=Some k)(known:forall s k,viewU s=Some k->at_ k=s)
 (polarity:forall k,p(at_ k)=H.pos(H.Existing k))(degree:forall k,a(at_ k)=H.aux(H.Existing k)).
Inductive inner:Set:=Before(s:U)|Local(k:H.local).
Definition ip x:=match x with Before s=>p s|Local k=>H.pos(H.Fresh k)end.
Definition ia x:=match x with Before s=>a s|Local k=>H.aux(H.Fresh k)end.
Definition it x y:=match x,y with Before s,Before t=>option_map(place Before)(tab s t)|_,_=>None end.
Definition label:=@RadixPositiveErase.label inner.
Definition old s:=@RadixPositiveErase.Old inner(Before s).
Definition local k:=@RadixPositiveErase.Old inner(Local k).
Definition gc:=@RadixPositiveErase.Ctl inner.
Definition phase k:=match k with H.Existing s=>old(at_ s)|H.Fresh c=>local c|H.GC z=>gc z end.
Definition view k:=match k with RadixPositiveErase.Old(Before s)=>option_map H.Existing(viewU s)
 |RadixPositiveErase.Old(Local c)=>Some(H.Fresh c)|RadixPositiveErase.Ctl z=>Some(H.GC z)end.
Definition pos:=RadixPositiveErase.pos ip.
Definition aux:=RadixPositiveErase.aux ia.
Definition existing:=RadixPositiveErase.table ip ia it 10.
Definition added x y:=match view x,view y with Some p,Some n=>option_map(place phase)(H.table p n)|_,_=>None end.
Definition table x y:=match existing x y with Some z=>Some z|None=>added x y end.
Lemma reflected_phase x:view(phase x)=Some x. Proof. destruct x;cbn [phase old local gc view];now rewrite ?reflected. Qed.
Lemma known_phase x s:view x=Some s->phase s=x.
Proof. destruct x as[[x|k]|k];cbn[view];try solve[intros E;injection E as <-;reflexivity];destruct(viewU x)as[d|]eqn:E;try discriminate;intros F;injection F as <-;unfold phase,old;now rewrite(@known x d E). Qed.
Lemma phase_pos s:pos(phase s)=H.pos s. Proof. destruct s;[apply polarity|reflexivity|reflexivity]. Qed.
Lemma phase_aux s:aux(phase s)=H.aux s. Proof. destruct s;[apply degree|reflexivity|reflexivity]. Qed.
Lemma prior p0 n z:existing p0 n=Some z->table p0 n=Some z. Proof. unfold table;now intros ->. Qed.
Lemma original s t z:tab s t=Some z->table(old s)(old t)=Some(place old z).
Proof. intro E;apply prior;change(option_map(place (@RadixPositiveErase.Old inner))(option_map(place Before)(tab s t))=Some(place old z));rewrite E;cbn[option_map];now rewrite place_twice. Qed.
Lemma unmodified s t:t<>at_ H.Context->t<>at_ H.Finish->
 table(old s)(old t)=option_map(place old)(tab s t).
Proof. intros NC NF;destruct(tab s t)as[z|]eqn:E;[exact(@original s t z E)|].
 unfold table;change(match option_map(place (@RadixPositiveErase.Old inner))(option_map(place Before)(tab s t))with Some g=>Some g|None=>added(old s)(old t)end=None).
 rewrite E;unfold added;cbn[old view];destruct(viewU s)as[x|]eqn:P,(viewU t)as[y|]eqn:N;try reflexivity.
 destruct x,y;try reflexivity;exfalso;first[exact(NC(eq_sym(@known t _ N)))|exact(NF(eq_sym(@known t _ N)))].
Qed.
Lemma collect s:pos s=true->aux s<=10->table s(gc RadixPositiveErase.Erase)=Some(RadixPositiveErase.template gc(aux s)).
Proof. intros P A0;apply prior,RadixPositiveErase.collect_old;assumption. Qed.
Lemma restart:table(gc RadixPositiveErase.Done)(gc RadixPositiveErase.Pending)=Some(RadixPositiveErase.restart gc).
Proof. apply prior;reflexivity. Qed.
Hypotheses(room:tab(at_ H.Ready)(at_ H.Context)=None)(outlet:tab(at_ H.Emitted)(at_ H.Finish)=None).
Lemma vacant x y z:H.table x y=Some z->existing(phase x)(phase y)=None.
Proof. destruct x as[x|c|g],y as[y|d|h];try destruct x;try destruct y;try destruct c;try destruct d;try destruct g;try destruct h;try discriminate;try reflexivity.
 all:intro E;cbn [existing phase old RadixPositiveErase.table it];first[now rewrite room|now rewrite outlet]. Qed.
Lemma active x y z:H.table x y=Some z->table(phase x)(phase y)=Some(place phase z).
Proof. intro E;unfold table,added;rewrite(@vacant _ _ _ E),!reflected_phase,E;reflexivity. Qed.
Lemma core k:rules_well_formed p a tab k->rules_well_formed ip ia it k.
Proof. intros WF [x|x][y|y]z E;try discriminate;cbn[it]in E;destruct(tab x y)as[g|]eqn:F;try discriminate;injection E as <-;exact(@embedded _ _ Before p ip a ia tab k x y g(fun _=>eq_refl)(fun _=>eq_refl)WF F). Qed.
Theorem signature k:rules_well_formed p a tab k->rules_well_formed pos aux table(Nat.max k 24).
Proof. intros WF x y g;unfold table;destruct(existing x y)as[z|]eqn:E.
 - intros G;injection G as <-;destruct(@RadixPositiveErase.signature inner ip ia it 10 k(@core k WF)x y z E)as[P[N[F[B[A M]]]]];repeat split;try assumption;lia.
 - unfold added;destruct(view x)as[l|]eqn:L,(view y)as[r|]eqn:R;try discriminate;destruct(H.table l r)as[z|]eqn:F;try discriminate;intros G;injection G as <-;
   rewrite <-(@known_phase x l L),<-(@known_phase y r R);destruct(@embedded _ _ phase H.pos pos H.aux aux H.table 24 l r z phase_pos phase_aux H.signature F)as[P[N[V[B[A M]]]]];repeat split;try assumption;lia. Qed.
End Host.
Print Assumptions signature.
