From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortFusion RAMPortRuleIntegrity.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts.
From PTSrk.ExplicitPTS.research Require RadixScatterNextAtlasRows RadixScatterNextRender RadixScatterNextPacking RadixScatterNextPieceHost
 RadixScatterNextAffinePorts RadixScatterNextPiecePairs RadixLevelHost RadixAdjacentPorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module A:=RadixScatterNextAtlasRows. Module R:=RadixScatterNextRender. Module P:=RadixScatterNextPacking. Module K:=RadixScatterNextPieceHost.
Inductive data:Set:=Raw|Tagged|Source|Parent(tag:bool).
Inductive bridge:Set:=Std(s:RadixPorts.symbol)|Alu(c:RadixScatterNextAffinePorts.cmd)|Site|Sites|Data(d:data).
Inductive symbol:Set:=Core(s:K.symbol)|Datum(d:data)|Atlas(s:A.symbol)|Render(s:R.symbol)|Pack(s:P.symbol).
Definition wire b:=match b with Std s=>Core(K.sort s)|Alu c=>Core(K.Piece c)|Site=>Core(K.Bundle RadixScatterNextPiecePairs.Slot)
 |Sites=>Core(K.Bundle RadixScatterNextPiecePairs.Forks)|Data d=>Datum d end.
Definition bridge_of s:=match s with Core(K.Core(RadixLevelHost.Adj a))=>option_map Std(RadixLevelHost.as_sort a)
 |Core(K.Piece c)=>Some(Alu c)|Core(K.Bundle RadixScatterNextPiecePairs.Slot)=>Some Site|Core(K.Bundle RadixScatterNextPiecePairs.Forks)=>Some Sites
 |Datum d=>Some(Data d)|_=>None end.
Lemma wire_back b:bridge_of(wire b)=Some b.
Proof. destruct b;try reflexivity;cbn [wire bridge_of K.sort RadixLevelHost.sort];now rewrite RadixLevelHost.sort_decodes. Qed.
Lemma back_wire s b:bridge_of s=Some b->wire b=s.
Proof. destruct s as[[j|j|j| |]|j|j|j|j];try destruct j;cbn [bridge_of];try discriminate;try (intro E;inversion E;reflexivity).
 match goal with |-context[RadixLevelHost.as_sort ?a]=>destruct(RadixLevelHost.as_sort a)eqn:X end;try discriminate;intro E;inversion E;unfold wire,K.sort,RadixLevelHost.sort;now rewrite(RadixLevelHost.sort_faithful _ X). Qed.
Definition apos s:=match s with A.Old(A.E.Old(A.F.Old(A.C.Old(A.C.H.Old(A.C.H.P.Sort a)))))=>Some(Std a)
 |A.Cmd A.Ready=>Some(Data Raw)|A.Old(A.E.Old(A.F.Cmd A.F.Tagged))=>Some(Data Tagged)
 |A.Old(A.E.Old(A.F.Old(A.C.Cmd A.C.Source)))=>Some(Data Source)|A.Old(A.E.Cmd A.E.Original)=>Some(Data(Parent false))
 |A.Old(A.E.Old(A.F.Old(A.C.Cmd A.C.Window)))=>Some(Data(Parent true))|_=>None end.
Definition aget b:=match b with Std a=>Some(A.sort a)|Data Raw=>Some(A.Cmd A.Ready)|Data Tagged=>Some(A.Old(A.E.Old(A.F.Cmd A.F.Tagged)))
 |Data Source=>Some(A.Old(A.E.Old(A.F.Old(A.C.Cmd A.C.Source))))|Data(Parent false)=>Some(A.Old(A.E.Cmd A.E.Original))
 |Data(Parent true)=>Some(A.Old(A.E.Old(A.F.Old(A.C.Cmd A.C.Window))))|_=>None end.
Definition rpos s:=match s with R.Old(R.E.Main(R.E.Q.Old(R.D.Sort a)))=>Some(Std a)|R.Old(R.E.Main(R.E.Q.Code c))=>Some(Alu c)
 |R.Old(R.E.Cmd R.E.Slot)=>Some Site|R.Cmd R.Raw=>Some(Data Raw)|R.Cmd R.Tagged=>Some(Data Tagged)|R.Cmd R.Source=>Some(Data Source)
 |R.Cmd(R.Parent tag)=>Some(Data(Parent tag))|_=>None end.
Definition rget b:=match b with Std a=>Some(R.sort a)|Alu c=>Some(R.Old(R.E.Main(R.E.Q.Code c)))|Site=>Some(R.Old(R.E.Cmd R.E.Slot))|Sites=>None
 |Data Raw=>Some(R.Cmd R.Raw)|Data Tagged=>Some(R.Cmd R.Tagged)|Data Source=>Some(R.Cmd R.Source)|Data(Parent tag)=>Some(R.Cmd(R.Parent tag))end.
Definition ppos s:=match s with P.Sort a=>Some(Std a)|P.Cmd(P.Branch P.IntervalProgram)=>Some(Alu RadixScatterNextAffinePorts.DirFork)
 |P.Cmd(P.Branch P.ParentProgram)=>Some Sites|_=>None end.
Definition pget b:=match b with Std a=>Some(P.Sort a)|Alu RadixScatterNextAffinePorts.DirFork=>Some(P.Cmd(P.Branch P.IntervalProgram))
 |Sites=>Some(P.Cmd(P.Branch P.ParentProgram))|_=>None end.
Definition draw {X:Set}(own:X->symbol)(view:X->option bridge)x:=match view x with Some b=>wire b|None=>own x end.
Definition back {X:Set}(unown:symbol->option X)(view:X->option bridge)(get:bridge->option X)(s:symbol):=
 match unown s with Some x=>match view x with None=>Some x|Some _=>None end|None=>match bridge_of s with Some b=>get b|None=>None end end.
Definition atlas:=draw Atlas apos. Definition render:=draw Render rpos. Definition pack:=draw Pack ppos.
Definition unatlas s:=match s with Atlas x=>Some x|_=>None end.
Definition unrender s:=match s with Render x=>Some x|_=>None end.
Definition unpack s:=match s with Pack x=>Some x|_=>None end.
Lemma amatch s b:apos s=Some b->aget b=Some s.
Proof. destruct s as[[[[[[x|x]|x|x]|x]|x]|x]|x];try destruct x;cbn;try discriminate;intro E;inversion E;reflexivity. Qed.
Lemma rmatch s b:rpos s=Some b->rget b=Some s.
Proof. destruct s as[[[[x|x]|x|x]|x|x]|x];try destruct x;cbn;try discriminate;intro E;inversion E;reflexivity. Qed.
Lemma pmatch s b:ppos s=Some b->pget b=Some s.
Proof. destruct s as[x|x];try destruct x;try destruct k;cbn;try discriminate;intro E;inversion E;reflexivity. Qed.
Lemma amatched b s:aget b=Some s->apos s=Some b.
Proof. destruct b as[s'|c| | |d];try destruct d;try destruct tag;cbn;try discriminate;intro E;inversion E;reflexivity. Qed.
Lemma rmatched b s:rget b=Some s->rpos s=Some b.
Proof. destruct b as[s'|c| | |d];try destruct d;cbn;try discriminate;intro E;inversion E;reflexivity. Qed.
Lemma pmatched b s:pget b=Some s->ppos s=Some b.
Proof. destruct b as[s'|c| | |d];try destruct c;cbn;try discriminate;intro E;inversion E;reflexivity. Qed.
Section Codec.
Context {X:Set}(own:X->symbol)(unown:symbol->option X)(view:X->option bridge)(get:bridge->option X)
 (getview:forall x b,view x=Some b->get b=Some x)(viewget:forall b x,get b=Some x->view x=Some b)
 (private:forall x,unown(own x)=Some x)(owned:forall s x,unown s=Some x->own x=s)(outside:forall b,unown(wire b)=None).
Lemma returns x:back unown view get(draw own view x)=Some x.
Proof. unfold back,draw;destruct(view x)as[b|]eqn:H;[rewrite outside,wire_back;apply getview,H|rewrite private,H;reflexivity]. Qed.
Lemma represents s x:back unown view get s=Some x->draw own view x=s.
Proof. unfold back,draw;destruct(unown s)as [z|]eqn:U.
 - destruct(view z)eqn:V;try discriminate;intro E;injection E as <-;rewrite V;apply owned,U.
 - destruct(bridge_of s)as[b|]eqn:B;try discriminate;intro E;rewrite(viewget E);apply back_wire,B. Qed.
End Codec.
Definition positive s:=match s with Core a=>K.positive a|Datum _=>true|Atlas a=>A.positive a|Render r=>R.positive r|Pack p=>P.positive p end.
Definition arity s:=match s with Core a=>K.arity a|Datum Raw=>9|Datum Tagged|Datum(Parent _)=>2|Datum Source=>3|Atlas a=>A.arity a|Render r=>R.arity r|Pack p=>P.arity p end.
Lemma base_pol s:positive(wire(Std s))=RadixPorts.positive s. Proof. apply K.sort_pol. Qed.
Lemma base_arity s:arity(wire(Std s))=RadixPorts.aux s. Proof. apply RadixLevelHost.sort_arity. Qed.
Lemma apol s:positive(atlas s)=A.positive s.
Proof. destruct s as[[[[[[x|x]|x|x]|x]|x]|x]|x];try reflexivity;try apply base_pol;destruct x;reflexivity. Qed.
Lemma aarity s:arity(atlas s)=A.arity s.
Proof. destruct s as[[[[[[x|x]|x|x]|x]|x]|x]|x];try reflexivity;try apply base_arity;destruct x;reflexivity. Qed.
Lemma rpol s:positive(render s)=R.positive s.
Proof. destruct s as[[[[x|x]|x|x]|x|x]|x];try reflexivity;try apply base_pol;destruct x;reflexivity. Qed.
Lemma rarity s:arity(render s)=R.arity s.
Proof. destruct s as[[[[x|x]|x|x]|x|x]|x];try reflexivity;try apply base_arity;destruct x;reflexivity. Qed.
Lemma ppol s:positive(pack s)=P.positive s.
Proof. destruct s as[x|x];try apply base_pol;destruct x;try destruct k;reflexivity. Qed.
Lemma parity s:arity(pack s)=P.arity s.
Proof. destruct s as[x|x];try apply base_arity;destruct x;try destruct k;reflexivity. Qed.
Definition pull {X:Set} (decode:symbol->option X)(i:X->symbol)(T:X->X->option(graph@{Set Set Set Set} X nat))x y:=
 match decode x,decode y with Some a,Some b=>option_map(place i)(T a b)|_,_=>None end.
Definition at_side:=pull(back unatlas apos aget)atlas A.table.
Definition ren_side:=pull(back unrender rpos rget)render R.table.
Definition pack_side:=pull(back unpack ppos pget)pack P.table.
Definition table x y:=match y with Core b=>match x with Core a=>option_map(place Core)(K.table a b)|_=>None end
 |Datum _=>None|Atlas _=>at_side x y|Render _=>ren_side x y|Pack _=>pack_side x y end.
Lemma adec x:back unatlas apos aget(atlas x)=Some x.
Proof. apply(@returns _ Atlas _ _ _ amatch (fun _=>eq_refl));destruct b;reflexivity. Qed.
Lemma rdec x:back unrender rpos rget(render x)=Some x.
Proof. apply(@returns _ Render _ _ _ rmatch (fun _=>eq_refl));destruct b;reflexivity. Qed.
Lemma pdec x:back unpack ppos pget(pack x)=Some x.
Proof. apply(@returns _ Pack _ _ _ pmatch (fun _=>eq_refl));destruct b;reflexivity. Qed.
Lemma arep s x:back unatlas apos aget s=Some x->atlas x=s.
Proof. apply(@represents _ Atlas _ _ _ amatched);intros y z;destruct y;try discriminate;intro E;inversion E;reflexivity. Qed.
Lemma rrep s x:back unrender rpos rget s=Some x->render x=s.
Proof. apply(@represents _ Render _ _ _ rmatched);intros y z;destruct y;try discriminate;intro E;inversion E;reflexivity. Qed.
Lemma prep s x:back unpack ppos pget s=Some x->pack x=s.
Proof. apply(@represents _ Pack _ _ _ pmatched);intros y z;destruct y;try discriminate;intro E;inversion E;reflexivity. Qed.
Lemma core_table p n:table(Core p)(Core n)=option_map(place Core)(K.table p n).
Proof. reflexivity. Qed.
Definition sort s:=wire(Std s).
Lemma st p n:table(sort p)(sort n)=option_map(place sort)(RadixPorts.table p n).
Proof. change(option_map(place Core)(K.table(K.sort p)(K.sort n))=option_map(place sort)(RadixPorts.table p n));rewrite K.sort_table;destruct(RadixPorts.table p n);[cbn;rewrite place_twice|];reflexivity. Qed.
Lemma ast p n:A.table(A.sort p)(A.sort n)=option_map(place A.sort)(RadixPorts.table p n).
Proof. destruct p,n;repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Lemma rst p n:R.table(R.sort p)(R.sort n)=option_map(place R.sort)(RadixPorts.table p n).
Proof. destruct p,n;repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Lemma pst p n:P.table(P.Sort p)(P.Sort n)=option_map(place P.Sort)(RadixPorts.table p n).
Proof. destruct p,n;repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Lemma only_ast x n g:A.table x(A.sort n)=Some g->exists a,x=A.sort a.
Proof. destruct x as[[[[[[x|x]|x|x]|x]|x]|x]|x];try discriminate;[intros _;exists x;reflexivity|];destruct x,n;discriminate. Qed.
Lemma only_rst x n g:R.table x(R.sort n)=Some g->exists a,x=R.sort a.
Proof. destruct x as[[[[x|x]|x|x]|x|x]|x];try discriminate;[intros _;exists x;reflexivity|];destruct x,n;discriminate. Qed.
Lemma only_pst x n g:P.table x(P.Sort n)=Some g->exists a,x=P.Sort a.
Proof. destruct x as[x|x];[intro;exists x;reflexivity|destruct x,n;try discriminate;repeat match goal with b:bool|-_=>destruct b end;discriminate]. Qed.
Lemma acase p n g:A.table p(A.sort n)=Some g->table(atlas p)(atlas(A.sort n))=Some(place atlas g).
Proof. intro H;destruct(only_ast _ _ H)as [s ->];rewrite ast in H;change(table(sort s)(sort n)=Some(place atlas g));rewrite st;destruct(RadixPorts.table s n);try discriminate;inversion H;subst;cbn [option_map];rewrite place_twice;reflexivity. Qed.
Lemma rcase p n g:R.table p(R.sort n)=Some g->table(render p)(render(R.sort n))=Some(place render g).
Proof. intro H;destruct(only_rst _ _ H)as [s ->];rewrite rst in H;change(table(sort s)(sort n)=Some(place render g));rewrite st;destruct(RadixPorts.table s n);try discriminate;inversion H;subst;cbn [option_map];rewrite place_twice;reflexivity. Qed.
Lemma pcase p n g:P.table p(P.Sort n)=Some g->table(pack p)(pack(P.Sort n))=Some(place pack g).
Proof. intro H;destruct(only_pst _ _ H)as [s ->];rewrite pst in H;change(table(sort s)(sort n)=Some(place pack g));rewrite st;destruct(RadixPorts.table s n);try discriminate;inversion H;subst;cbn [option_map];rewrite place_twice;reflexivity. Qed.
Lemma atlas_hit p n g:A.table p n=Some g->table(atlas p)(atlas n)=Some(place atlas g).
Proof. intro T;destruct(apos n)as[b|]eqn:N.
 - pose proof(amatch _ N)as X;pose proof(@A.signature _ _ _ T)as(_&Bad&_);destruct b as[s|c| | |d];try discriminate;[injection X as <-;apply acase,T|].
   destruct d;try destruct tag;injection X as <-;discriminate.
 - assert(Y:atlas n=Atlas n)by(unfold atlas,draw;now rewrite N).
   rewrite Y;change(at_side(atlas p)(Atlas n)=Some(place atlas g));rewrite <-Y;unfold at_side,pull;now rewrite !adec,T. Qed.
Lemma render_hit p n g:R.table p n=Some g->table(render p)(render n)=Some(place render g).
Proof. intro T;destruct(rpos n)as[b|]eqn:N.
 - pose proof(rmatch _ N)as X;pose proof(@R.signature _ _ _ T)as(_&Bad&_);destruct b as[s|c| | |d];try discriminate.
   + injection X as <-;apply rcase,T.
   + injection X as <-;destruct p as[[[[a|a]|a|a]|a|a]|a];try discriminate;destruct a;discriminate.
   + injection X as <-;discriminate.
   + destruct d;injection X as <-;discriminate.
 - assert(Y:render n=Render n)by(unfold render,draw;now rewrite N).
   rewrite Y;change(ren_side(render p)(Render n)=Some(place render g));rewrite <-Y;unfold ren_side,pull;now rewrite !rdec,T. Qed.
Lemma pack_hit p n g:P.table p n=Some g->table(pack p)(pack n)=Some(place pack g).
Proof. intro T;destruct(ppos n)as[b|]eqn:N.
 - pose proof(pmatch _ N)as X;pose proof(@P.signature _ _ _ T)as(_&Bad&_);destruct b as[s|c| | |d];try discriminate.
   + injection X as <-;apply pcase,T.
   + destruct c;try discriminate;injection X as <-;discriminate.
   + injection X as <-;discriminate.
 - assert(Y:pack n=Pack n)by(unfold pack,draw;now rewrite N).
   rewrite Y;change(pack_side(pack p)(Pack n)=Some(place pack g));rewrite <-Y;unfold pack_side,pull;now rewrite !pdec,T. Qed.
Definition good p n rhs:=intact positive arity p n rhs /\ size rhs<=15.
Lemma copied {X:Set}(i:X->symbol)(pol:X->bool)(ar:X->nat)(src:X->X->option(graph@{Set Set Set Set} X nat))bound
 (Pol:forall s,positive(i s)=pol s)(Ar:forall s,arity(i s)=ar s)(Sig:rules_well_formed pol ar src bound):bound<=15->
 forall x y g,option_map(place i)(src x y)=Some g->good(i x)(i y)g.
Proof. intros B x y g E;split;[eapply inherit;eauto|];destruct(src x y)as[r|]eqn:H;try discriminate;inversion E;rewrite regraph_size;destruct(Sig _ _ _ H)as(_&_&_&_&_&Size);lia. Qed.
Lemma pulled {X:Set}(i:X->symbol)(d:symbol->option X)(pol:X->bool)(ar:X->nat)(src:X->X->option(graph@{Set Set Set Set} X nat))cap
 (P:forall s,positive(i s)=pol s)(A:forall s,arity(i s)=ar s)(Sig:rules_well_formed pol ar src cap)
 (B:cap<=15)(F:forall s x,d s=Some x->i x=s) x y g:pull d i src x y=Some g->good x y g.
Proof. unfold pull;destruct(d x)eqn:X1,(d y)eqn:Y;try discriminate;intro E;rewrite <-(F _ _ X1),<-(F _ _ Y);exact(@copied _ i _ _ _ _ P A Sig B _ _ _ E). Qed.
Theorem signature:rules_well_formed positive arity table 15.
Proof. intros x y g E;assert(G:good x y g).
 { destruct y as[b|b|b|b|b];[destruct x as[a|a|a|a|a];try discriminate;eapply(@copied _ Core _ _ _ _ (fun _=>eq_refl)(fun _=>eq_refl)K.signature);[lia|exact E]|discriminate| | |].
   - exact(@pulled _ atlas _ _ _ _ _ apol aarity A.signature ltac:(lia) arep _ _ _ E).
   - exact(@pulled _ render _ _ _ _ _ rpol rarity R.signature ltac:(lia) rrep _ _ _ E).
   - exact(@pulled _ pack _ _ _ _ _ ppol parity P.signature ltac:(lia) prep _ _ _ E). }
 unfold good,intact in G;tauto. Qed.
Print Assumptions signature.
Print Assumptions atlas_hit.
Print Assumptions render_hit.
Print Assumptions pack_hit.
