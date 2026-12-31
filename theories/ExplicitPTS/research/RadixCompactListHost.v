From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixCompactListRules.
Set Implicit Arguments.
Set Universe Polymorphism.
Module R:=RadixCompactListRules.
Definition observed x:=match x with R.Collected|R.Archive|R.Job _|R.SharedJob|R.Nil|R.ScalarLoop _|R.DomainPresent|R.DomainAbsent|R.Raw|R.Borrow _|R.ScalarResult _|R.One _|R.Issued=>true|_=>false end.
Definition touches s:=match s with R.C _=>true|R.X x=>observed x end.
Lemma encounters p n g:R.table p n=Some g->touches p=true /\touches n=true.
Proof. destruct p as[s|c],n as[k|d];try discriminate;try solve[destruct s;cbn;auto;discriminate|destruct k;cbn;auto;destruct c;discriminate];auto. Qed.
Section Host.
Variables (A:Set)(inject:R.socket->A)(project:A->option R.socket).
Hypotheses (reflected:forall x,observed x=true->project(inject x)=Some x)(inverse:forall a x,project a=Some x->inject x=a).
Variables (positive:A->bool)(arity:A->nat)(base:A->A->option(graph@{Set Set Set Set} A nat)).
Hypotheses (pol:forall x,positive(inject x)=R.sign x)(deg:forall x,arity(inject x)=R.degree x).
Inductive label:Set:=Engine(k:A)|Control(k:R.ctl).
Definition stage k:=match k with R.X x=>Engine(inject x)|R.C c=>Control c end.
Definition view k:=match k with Engine s=>option_map R.X(project s)|Control c=>Some(R.C c)end.
Definition pos k:=match k with Engine s=>positive s|Control c=>R.pos(R.C c)end.
Definition aux k:=match k with Engine s=>arity s|Control c=>R.aux(R.C c)end.
Lemma stage_ref k:touches k=true->view(stage k)=Some k. Proof. destruct k;intros I;cbn [stage view];[now rewrite reflected by exact I|reflexivity]. Qed.
Lemma stage_inv k s:view k=Some s->stage s=k. Proof. destruct k as[a|c];cbn[view];[destruct(project a)as[x|]eqn:E;try discriminate;intros H;injection H as <-;cbn[stage];now rewrite(inverse E)|intros H;injection H as <-;reflexivity]. Qed.
Lemma stage_pos k:pos(stage k)=R.pos k. Proof. destruct k;[apply pol|reflexivity]. Qed.
Lemma stage_aux k:aux(stage k)=R.aux k. Proof. destruct k;[apply deg|reflexivity]. Qed.
Definition added p n:=match view p,view n with Some x,Some y=>option_map(place stage)(R.table x y)|_,_=>None end.
Definition table p n:=match p,n with Engine a,Engine b=>option_map(place Engine)(base a b)|_,_=>added p n end.
Lemma base_table a b:table(Engine a)(Engine b)=option_map(place Engine)(base a b). Proof. reflexivity. Qed.
Lemma stage_hit p n g:R.table p n=Some g->table(stage p)(stage n)=Some(place stage g).
Proof. intros H;destruct(@encounters p n g H)as[A0 B0];destruct p,n;try discriminate;match type of H with R.table ?xp ?yn=Some _=>change(added(stage xp)(stage yn)=Some(place stage g))end;unfold added;rewrite (stage_ref _ A0),(stage_ref _ B0),H;reflexivity. Qed.
Lemma signature K:rules_well_formed positive arity base K->rules_well_formed pos aux table(Nat.max K 20).
Proof. intros Old p n g G;destruct p as[a|c],n as[b|d].
 1:{rewrite base_table in G;destruct(base a b)as[z|]eqn:Z;try discriminate;injection G as <-;destruct(@embedded _ _ Engine positive pos arity aux base K a b z(fun _=>eq_refl)(fun _=>eq_refl)Old Z)as[P[N[F[B[Ari C]]]]];repeat split;try assumption;lia. }
 all:match type of G with table ?p ?n=Some _=>change(added p n=Some g)in G end;unfold added in G;
 repeat match type of G with context[view ?x]=>let X:=fresh in destruct(view x)as[X|]eqn:?;try discriminate end;
 match type of G with option_map _ (R.table ?x ?y)=Some _=>destruct(R.table x y)as[z|]eqn:Z;try discriminate;injection G as <-;
 match goal with K:view _ =Some x,J:view _=Some y|-_=>rewrite <-(stage_inv _ K),<-(stage_inv _ J)end;
 destruct(@embedded _ _ stage R.pos pos R.aux aux R.table 20 x y z stage_pos stage_aux R.signature Z)as[P[N[F[B[Ari C]]]]];repeat split;try assumption;lia end. Qed.
End Host.
Print Assumptions signature.
