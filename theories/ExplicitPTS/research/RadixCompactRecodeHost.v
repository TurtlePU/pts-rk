From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixRAMTreeRecode.
Set Implicit Arguments.
Set Universe Polymorphism.
Module R:=RadixRAMTreeRecode.
Section Install.
Context {U:Set}(p:U->bool)(a:U->nat)(tab:U->U->option(graph@{Set Set Set Set} U nat)).
Variables (src dst:NetWords.head->U)(view:U->option NetWords.head).
Hypotheses (reflected:forall h,view(src h)=Some h)(known:forall s h,view s=Some h->src h=s)
 (ip:forall h,p(src h)=true)(ia:forall h,a(src h)=NetWords.arity h)
 (op:forall h,p(dst h)=true)(oa:forall h,a(dst h)=NetWords.arity h).
Inductive label:Set:=Old(k:U)|Move(c:R.ctl).
Definition installed s:=match s with R.Input h=>Old(src h)|R.Output h=>Old(dst h)|R.Control c=>Move c end.
Definition pos k:=match k with Old s=>p s|Move c=>R.pos(R.Control c)end.
Definition aux k:=match k with Old s=>a s|Move c=>R.aux(R.Control c)end.
Definition table x y:=match x,y with Old s,Old t=>option_map(place Old)(tab s t)
 |Old s,Move c=>match view s with Some h=>option_map(place installed)(R.table(R.Input h)(R.Control c))|None=>None end
 |Move u,Move v=>option_map(place installed)(R.table(R.Control u)(R.Control v))|_,_=>None end.
Lemma pol s:pos(installed s)=R.pos s. Proof. destruct s;[apply ip|apply op|reflexivity]. Qed.
Lemma ar s:aux(installed s)=R.aux s. Proof. destruct s;[apply ia|apply oa|reflexivity]. Qed.
Lemma active x y z:R.table x y=Some z->table(installed x)(installed y)=Some(place installed z).
Proof. destruct x as[x|x|x],y as[y|y|y];try solve[destruct x;try discriminate;destruct y;discriminate].
 - cbn [table installed];rewrite reflected;intros ->;reflexivity.
 - cbn [table installed];intros ->;reflexivity. Qed.
Theorem signature k:rules_well_formed p a tab k->rules_well_formed pos aux table(Nat.max k 4).
Proof. intros WF x y g;destruct x as[x|x],y as[y|y];cbn [table];try discriminate.
 - destruct(tab x y)as[z|]eqn:E;try discriminate;intros G;injection G as <-;destruct(@embedded _ _ Old p pos a aux tab k x y z(fun _=>eq_refl)(fun _=>eq_refl)WF E)as[P[N[F[B[A M]]]]];repeat split;try assumption;lia.
 - destruct(view x)as[h|]eqn:E;try discriminate;destruct(R.table(R.Input h)(R.Control y))as[z|]eqn:K;try discriminate;intros G;injection G as <-;rewrite <-(@known x h E);
   destruct(@embedded _ _ installed R.pos pos R.aux aux R.table 4 (R.Input h)(R.Control y)z pol ar R.signature K)as[P[N[F[B[A M]]]]];repeat split;try assumption;lia.
 - destruct(R.table(R.Control x)(R.Control y))as[z|]eqn:K;try discriminate;intros G;injection G as <-;
   destruct(@embedded _ _ installed R.pos pos R.aux aux R.table 4 (R.Control x)(R.Control y)z pol ar R.signature K)as[P[N[F[B[A M]]]]];repeat split;try assumption;lia. Qed.
End Install.
Print Assumptions signature.
