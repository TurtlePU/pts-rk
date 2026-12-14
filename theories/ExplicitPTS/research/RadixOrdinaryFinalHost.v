From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryHost RadixOrdinaryOverwrite RadixOrdinaryCompare RadixPoolHost RadixPositionPorts.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive label:Set:=Prep(s:RadixOrdinaryHost.label)|Guard(c:RadixOrdinaryCompare.ctl)|Erase.
Definition base s:=Prep(RadixOrdinaryHost.K(RadixPoolHost.K s)).
Definition tested s:=match s with RadixOrdinaryCompare.K x=>base x|RadixOrdinaryCompare.C c=>Guard c end.
Definition installed s:=match s with RadixOrdinaryOverwrite.K x=>tested x|RadixOrdinaryOverwrite.Erase=>Erase end.
Definition view s:=match s with Prep(RadixOrdinaryHost.K(RadixPoolHost.K x))=>Some(RadixOrdinaryOverwrite.base x)
 |Guard c=>Some(RadixOrdinaryOverwrite.K(RadixOrdinaryCompare.C c))|Erase=>Some RadixOrdinaryOverwrite.Erase|_=>None end.
Definition pos s:=match s with Prep x=>RadixOrdinaryHost.pos x|Guard c=>RadixOrdinaryCompare.pos(RadixOrdinaryCompare.C c)|_=>false end.
Definition aux s:=match s with Prep x=>RadixOrdinaryHost.aux x|Guard c=>RadixOrdinaryCompare.aux(RadixOrdinaryCompare.C c)|_=>2 end.
Definition extra p n:=match view p,view n with Some x,Some y=>option_map(place installed)(RadixOrdinaryOverwrite.table x y)|_,_=>None end.
Definition table p n:=match p,n with Prep x,Prep y=>match RadixOrdinaryHost.table x y with Some g=>Some(place Prep g)|None=>extra p n end|_,_=>extra p n end.
Lemma inv p x:view p=Some x->installed x=p.
Proof. unfold view;intro E;repeat match type of E with context[match ?k with _=>_ end]=>is_var k;destruct k;try discriminate end;injection E as <-;reflexivity. Qed.
Lemma left_inverse s:view(installed s)=Some s. Proof. destruct s as[[x|x]|];reflexivity. Qed.
Lemma polarity s:pos(installed s)=RadixOrdinaryOverwrite.pos s. Proof. destruct s as[[x|x]|];reflexivity. Qed.
Lemma arity s:aux(installed s)=RadixOrdinaryOverwrite.aux s. Proof. destruct s as[[x|x]|];reflexivity. Qed.
Lemma prep_active p n g:RadixOrdinaryHost.table p n=Some g->table(Prep p)(Prep n)=Some(place Prep g). Proof. intro E;unfold table;now rewrite E. Qed.
Lemma gate p n:extra(installed p)(installed n)=option_map(place installed)(RadixOrdinaryOverwrite.table p n).
Proof. unfold extra;now rewrite !left_inverse. Qed.
Lemma active p n g:RadixOrdinaryOverwrite.table p n=Some g->table(installed p)(installed n)=Some(place installed g).
Proof. intro H;destruct p as[[p|p]|],n as[[n|n]|].
 1:{ change(RadixOrdinaryOverwrite.table(RadixOrdinaryOverwrite.base p)(RadixOrdinaryOverwrite.base n)=Some g)in H;change(match option_map(place RadixOrdinaryHost.K)(option_map(place RadixPoolHost.K)(RadixPositionPorts.table p n))with Some x=>Some(place Prep x)|_=>extra(base p)(base n)end=Some(place installed g)).
   destruct(RadixPositionPorts.table p n)as[z|]eqn:E.
   - pose proof(@RadixOrdinaryOverwrite.from_base _ _ _ E)as Z;rewrite H in Z;injection Z as ->;cbn[option_map];now rewrite !place_twice.
   - change(extra(installed(RadixOrdinaryOverwrite.base p))(installed(RadixOrdinaryOverwrite.base n))=Some(place installed g));rewrite gate,H;reflexivity. }
 all:match type of H with RadixOrdinaryOverwrite.table ?p ?n=_=>change(extra(installed p)(installed n)=Some(place installed g));rewrite gate,H;reflexivity end.
Qed.
Lemma test_active p n g:RadixOrdinaryCompare.table p n=Some g->table(tested p)(tested n)=Some(place tested g).
Proof. intro E;pose proof(@active _ _ _ (@RadixOrdinaryOverwrite.from_compare _ _ _ E))as G;now rewrite place_twice in G. Qed.
Lemma base_active p n g:RadixPositionPorts.table p n=Some g->table(base p)(base n)=Some(place base g).
Proof. intro E;pose proof(@active _ _ _ (@RadixOrdinaryOverwrite.from_base _ _ _ E))as G;now rewrite place_twice in G. Qed.
Definition valid p n g:=pos p=true /\pos n=false /\Permutation.Permutation(free_names g)(seq 0(aux p+aux n)) /\bound_linear g /\graph_arity aux g=true /\size g<=12.
Lemma extra_ok p n g:extra p n=Some g->valid p n g.
Proof. unfold extra;destruct(view p)as[x|]eqn:X,(view n)as[y|]eqn:Y;try discriminate;destruct(RadixOrdinaryOverwrite.table x y)as[z|]eqn:S;try discriminate;intros E;injection E as <-;rewrite <-(inv _ X),<-(inv _ Y);exact(@embedded _ _ installed _ _ _ _ _ _ _ _ _ polarity arity RadixOrdinaryOverwrite.signature S). Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros p n g;destruct p as[p|p|],n as[n|n|];try apply extra_ok;unfold table;destruct(RadixOrdinaryHost.table p n)as[z|]eqn:H;[intro E;injection E as <-;exact(@embedded _ _ Prep _ _ _ _ _ _ _ _ _(fun _=>eq_refl)(fun _=>eq_refl)RadixOrdinaryHost.signature H)|apply extra_ok]. Qed.
Print Assumptions signature.
