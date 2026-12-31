From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixPortUnion.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Overlay.
Context {A B:Set}(supply:B->option A)(identify:A->option B).
Hypotheses (decode:forall b a,supply b=Some a->identify a=Some b)(encode:forall a b,identify a=Some b->supply b=Some a).
Local Abbreviation lift:=(RadixPortUnion.install supply).
Local Abbreviation base:=(@RadixPortUnion.Left A B).
Context(pa:A->bool)(pb:B->bool)(aa:A->nat)(ab:B->nat)
(ta:A->A->option(graph@{Set Set Set Set} A nat))(tb:B->B->option(graph@{Set Set Set Set} B nat)).
Hypotheses (pol:forall b a,supply b=Some a->pa a=pb b)(arity:forall b a,supply b=Some a->aa a=ab b).
Local Abbreviation more:=(RadixPortUnion.more supply identify tb).
Definition table p n:=match p,n with RadixPortUnion.Left a,RadixPortUnion.Left b=>match ta a b with Some z=>Some(place base z)|None=>more p n end|_,_=>more p n end.
Lemma base_hit p n g:ta p n=Some g->table(base p)(base n)=Some(place base g).
Proof. intro H;unfold table;now rewrite H. Qed.
Lemma exact p n:more(base p)(base n)=None->table(base p)(base n)=option_map(place base)(ta p n).
Proof. intro E;unfold table;now destruct(ta p n). Qed.
Hypothesis compatible:forall p n x y g h,supply p=Some x->supply n=Some y->tb p n=Some g->ta x y=Some h->place base h=place lift g.
Theorem hit p n g:tb p n=Some g->table(lift p)(lift n)=Some(place lift g).
Proof. intro R;pose proof(@RadixPortUnion.crossing A B supply identify decode tb p n g R)as H;unfold RadixPortUnion.install at 1 2 in H;unfold RadixPortUnion.install at 1 2;
 destruct(supply p)as[a|]eqn:P,(supply n)as[b|]eqn:N;try exact H;cbn[table];destruct(ta a b)as[z|]eqn:T;[rewrite(@compatible p n a b g z P N R T);reflexivity|exact H]. Qed.
Theorem signature k cap:rules_well_formed pa aa ta cap->rules_well_formed pb ab tb k->k<=cap->rules_well_formed(RadixPortUnion.pos pa pb)(RadixPortUnion.aux aa ab)table cap.
Proof. intros WF WG K [p|p][n|n]g E;try exact(@RadixPortUnion.supplement_bound _ _ supply identify encode _ _ _ _ tb pol arity k cap WG K _ _ g E).
 cbn[table]in E;destruct(ta p n)as[z|]eqn:T;[injection E as <-;exact(@embedded _ _ base pa (RadixPortUnion.pos pa pb) aa (RadixPortUnion.aux aa ab)ta cap p n z(fun _=>eq_refl)(fun _=>eq_refl) WF T)|exact(@RadixPortUnion.supplement_bound _ _ supply identify encode _ _ _ _ tb pol arity k cap WG K _ _ g E)]. Qed.
End Overlay.
Section Tags.
Context {S T:Set}(tags:list T)(at_:T->S)(eq_at:forall x t,{x=at_ t}+{x<>at_ t}).
Definition find_tag x:=find(fun t=>if eq_at x t then true else false)tags.
Lemma exact_tag x t:find_tag x=Some t->at_ t=x.
Proof. intro E;apply find_some in E as[_ E];destruct(eq_at x t);congruence. Qed.
Lemma reflect_tag t:(forall a,In a tags)->(forall x y,at_ x=at_ y->x=y)->find_tag(at_ t)=Some t.
Proof. intros Full Inj;destruct(find_tag(at_ t))as[u|]eqn:E.
 - f_equal;apply Inj;exact(@exact_tag (at_ t) u E).
 - unfold find_tag in E;apply find_none with(x:=t) in E;[destruct(eq_at(at_ t)t);congruence|apply Full]. Qed.
End Tags.
(* Decide equality to a fixed constructor path by visiting only its matching
   constructors. The type parameter of the host can occur on both sides. *)
Ltac split_tag l r:=tryif constr_eq l r then fail else
 first[is_var l;destruct l|lazymatch l with ?f ?x=>lazymatch r with ?g ?y=>first[split_tag x y|split_tag f g]end end].
Ltac decide_tag:=first[solve[left;reflexivity]|solve[right;discriminate]|
 lazymatch goal with |- sumbool (?x = ?y) _ =>let z:=eval cbv in y in split_tag x z;decide_tag end].
Print Assumptions signature.
