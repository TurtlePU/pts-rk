From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits RAMPortGraph RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest.
From PTSrk.ExplicitPTS.research Require RadixBackendExtent RadixOperandInstall RadixOperandPorts RadixOperandCopy RadixBackendWire RadixScatterNextOpen.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module I:=RadixOperandInstall. Module P:=RadixOperandPorts. Module B:=RadixBackendRelocate. Module D:=RadixOperandCopy. Module W:=RadixBackendWire.
Inductive adapter:Set:=Start|Both(mode:bool)|Saved(mode:bool).
Inductive label:Set:=Old(k:I.label)|Copy(k:D.cmd)|Local(c:adapter).
Definition from s:=match s with D.Keep k=>Old(I.from k)|D.C c=>Copy c end.
Definition syntax s:=Old(I.syntax s).
Definition data s:=Old(I.Old s).
Definition pos k:=match k with Old k=>I.positive k|Copy k=>D.pos(D.C k)|_=>false end.
Definition aux k:=match k with Old k=>I.arity k|Copy k=>D.aux(D.C k)|Local Start=>1|Local(Both _)=>3|Local(Saved _)=>4 end.
Definition view k:=match k with Old k=>option_map D.Keep(I.view k)|Copy c=>Some(D.C c)|_=>None end.
Definition selected p n:=match view p,view n with Some i,Some j=>option_map(place from)(D.table i j)|_,_=>None end.
Definition v:=@var label nat.
Definition table(p n:label):option(graph label nat):= match n,p with
 |Local Start,Old(I.Old(B.New(B.Ready m)))=>Some(equation(v 0)(node(Copy D.Clone)[node(Local(Both m))[v 1;v 2;v 3]]))
 |Local(Both m),Copy D.Pair=>Some(equation(v 0)(node(Old(I.Op(P.Visit File)))[node(Old(I.Op P.Stop))[];node(Old(I.Op P.Nil))[];
  node(Local(Saved m))[v 1;v 2;v 3;v 4]]))
 |Local _,_=>None
 |Old n,Old p=>option_map(place Old)(I.table p n)
 |_,_=>selected p n end.
Lemma reflected k:view(from k)=Some k. Proof. destruct k;[unfold view,from;rewrite I.reflected|];reflexivity. Qed.
Lemma faithful s k:view s=Some k->from k=s.
Proof. destruct s;cbn [view];try discriminate;[destruct(I.view k0)eqn:E|];intro F;try discriminate;inversion F;subst;[unfold from;f_equal;apply I.faithful,E|reflexivity]. Qed.
Lemma polar s:pos(from s)=D.pos s. Proof. destruct s;[apply I.polar|reflexivity]. Qed.
Lemma arity s:aux(from s)=D.aux s. Proof. destruct s;[apply I.ports|reflexivity]. Qed.
Lemma hit p n g:D.table p n=Some g->table(from p)(from n)=Some(place from g).
Proof. destruct p as [p|p],n as [n|n];try discriminate;try (destruct p,n;discriminate);destruct p,n;try discriminate;
 unfold table,selected,from,view;rewrite ?I.reflected;intro H;cbn [D.table] in H;try (injection H as <-;reflexivity);try (rewrite H;reflexivity). cbn [D.table];rewrite H;reflexivity. Qed.
Lemma embedded_old p n:table(Old p)(Old n)=option_map(place Old)(I.table p n).
Proof. destruct p as [p|p];[destruct p;try destruct c|];reflexivity. Qed.
Definition valid p n g:=pos p=true /\pos n=false /\Permutation.Permutation(free_names g)(seq 0(aux p+aux n)) /\bound_linear g /\graph_arity aux g=true /\size g<=12.
Lemma selected_ok p n g:selected p n=Some g->valid p n g.
Proof. unfold selected;destruct(view p)eqn:X,(view n)eqn:Y;try discriminate;destruct(D.table s s0)eqn:Z;try discriminate.
 intro E;injection E as <-;rewrite <-(faithful _ X),<-(faithful _ Y).
 destruct(@embedded _ _ from D.pos pos D.aux aux D.table 4 _ _ _ polar arity D.signature Z)as [U [N [W0 [D0 [A H]]]]];unfold valid;repeat split;try assumption;lia. Qed.
Definition checked p n:=match table p n with None=>true|Some g=>
 pos p &&negb(pos n)&&NetNativeRules.conserved(free_names g)(seq 0(aux p+aux n))&&NetPortNative.bound_ok g&&graph_arity aux g&&(size g<=?12)end.
Lemma checked_valid p n g:checked p n=true->table p n=Some g->valid p n g.
Proof. unfold checked,valid;intros C0 E0;rewrite E0,!andb_true_iff,negb_true_iff,Nat.leb_le in C0;
 destruct C0 as [[[[[P0 N] F] B0] A] L];repeat split;auto using NetNativeRules.conservation,NetPortNative.internal_ok. Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros p n g;change(table p n=Some g->valid p n g).
 destruct p as [p|p|p],n as [n|n|n];intro E;try exact (@selected_ok _ _ _ E).
 - rewrite embedded_old in E;destruct(I.table p n)eqn:X;try discriminate;injection E as <-;
   apply(@embedded _ _ Old I.positive pos I.arity aux I.table 12 p n _ (fun _=>eq_refl)(fun _=>eq_refl)I.signature X).
 - destruct p as [[p|p]|p],n;try discriminate;try (destruct p;discriminate);destruct p;try discriminate;eapply checked_valid;[reflexivity|exact E].
 - destruct p,n;try discriminate;eapply checked_valid;[reflexivity|exact E].
 - destruct p,n;discriminate.
Qed.
Definition hold {A:Set} m(pt h bank o:term label A):=node(Local(Saved m))[pt;h;bank;o].
Lemma graft_tree {A B0:Set}(f:A->term label B0)x:sub_term f(rename from(D.raw(P.tree x)))=rename syntax(drawing x).
Proof.
 assert(Word:forall bs,sub_term f(rename from(D.raw(P.word bs)))=rename syntax(T.word bs)).
 { induction bs;[reflexivity|]. change(@node label B0 (syntax(T.hd(Digit a)))[sub_term f(rename from(D.raw(P.word bs)))]=
   node(syntax(T.hd(Digit a)))[rename syntax(T.word bs)]);now rewrite IHbs. }
 unfold D.raw in *;induction x;cbn [P.tree drawing T.make rename sub_term map];rewrite !Word,?IHx,?IHx1,?IHx2,?IHx3,?IHx4;reflexivity.
Qed.
Lemma copy_path {A:Set} x(o:term label A):W.path pos table(equation(rename syntax(drawing x))(node(Copy D.Clone)[o]))(D.fee x)(D.fee x)
 (equation(node(Copy D.Pair)[rename syntax(drawing x);rename syntax(drawing x)])o).
Proof.
 set(f:=fun _:unit=>o);pose proof(@D.copy unit x(var tt))as X.
 assert(G:forall (x u:graph D.symbol unit)d w,W.path D.pos D.table x d w u->W.path pos table(graft from f x)d w(graft from f u)).
 { intros g u d w E;induction E;[constructor|]. eapply W.step;[|exact IHE];destruct H as [l r rhs E0].
   apply W.firing;apply(@RadixScatterNextOpen.graft_hit _ _ from D.pos pos D.table table polar hit unit A f _ _ _ E0). }
 pose proof(G _ _ _ _ X)as Path;unfold D.cloning,D.outcome,D.pair,D.c,graft,place,sub_graph in Path;
 cbn [rename sub_term map] in Path;rewrite !graft_tree in Path;exact Path.
Qed.
Lemma ground {U A B0:Set}(j:T.label->U)(f:A->term U B0)x:sub_term f(rename j(drawing x))=rename j(drawing x).
Proof.
 assert(Word:forall bs,sub_term f(rename j(T.word bs))=rename j(T.word bs)).
 { induction bs;[reflexivity|]. change(node(j(T.hd(Digit a)))[sub_term f(rename j(T.word bs))]=node(j(T.hd(Digit a)))[rename j(T.word bs)]);now rewrite IHbs. }
 induction x;cbn [drawing T.make rename sub_term map];rewrite !Word,?IHx,?IHx1,?IHx2,?IHx3,?IHx4;reflexivity.
Qed.
Definition forest {A:Set}(xs:list picked):term label A:=rename Old(I.forest xs).
Lemma select_path {A:Set} x(o:term label A):exists d,W.path pos table
 (equation(rename syntax(drawing x))(node(Old(I.Op(P.Visit File)))[node(Old(I.Op P.Stop))[];node(Old(I.Op P.Nil))[];o]))d d(equation(forest(choose File x []))o) /\ d<=3*P.weight x.
Proof.
 destruct(@P.file_scan unit x(var tt))as [d [X D0]];set(f:=fun _:unit=>o).
 pose proof(@W.transferred _ _ _ _ Old f I.positive pos I.table table (fun _=>eq_refl) embedded_old _ _ _ _
   (@I.transfer unit unit (fun z=>var z) _ _ _ _ X))as Path.
 assert(G:forall u,RAMPortGraph.sub_term f(rename Old(@I.forest unit u))=forest u).
 { induction u as [|[b a] u IH];[reflexivity|].
   unfold forest,I.forest in *;cbn [P.saved P.ctl rename sub_term map];rewrite IH.
   assert(Src:sub_term f(rename Old(rename I.from(P.tree a)))=rename Old(rename I.from(P.tree a))).
   { rewrite !I.on_syntax,!rename_twice;apply ground. }
   rewrite Src;reflexivity. }
 change(W.path pos table(graft Old f(equation(sub_term(fun z:unit=>var z)(rename I.from(P.tree x)))(I.handler(var tt))))d d
 (graft Old f(equation(sub_term(fun z:unit=>var z)(I.forest(choose File x [])))(var tt))))in Path.
 rewrite I.sub_tree,I.on_syntax,I.sub_forest in Path;unfold graft in Path;cbn [place sub_graph I.handler I.empty rename sub_term map]in Path;
 rewrite G,rename_twice in Path.
 pose proof(@ground _ unit A syntax f x)as S0.
 change(sub_term f(rename syntax(drawing x))=rename syntax(drawing x))in S0.
 change (fun z=>Old(I.syntax z))with syntax in Path;rewrite S0 in Path;exists d;auto.
Qed.
Lemma shared_ast {A:Set} x mode(h bank o:term label A):
 exists d,W.path pos table(equation(node(data(B.New(B.Ready mode)))[rename syntax(drawing x);h;bank])(node(Local Start)[o]))d d
 (equation(forest(choose File x []))(hold mode(rename syntax(drawing x))h bank o)) /\ d<=5*agents(@drawing A x)+2.
Proof.
 set(k:=hold mode(rename syntax(drawing x))h bank o).
 destruct(@select_path A x k)as [d [Sel D0]];exists(1+(D.fee x+(1+d))).
 split;[|pose proof(@D.budget A x);pose proof(@I.charged A x);lia].
 eapply W.step;[apply W.firing;reflexivity|];eapply W.link;[apply copy_path|];eapply W.step;[apply W.firing;reflexivity|exact Sel].
Qed.
Theorem shared {A:Set} pt mode f(h bank o:term label A):T.represents pt(CompactRecords.library_node f)->
 exists xs d,Forall2 meaning xs(RadixOperands.file_operands f) /\
 W.path pos table(equation(node(data(B.New(B.Ready mode)))[rename syntax pt;h;bank])(node(Local Start)[o]))d d
 (equation(forest xs)(hold mode(rename syntax pt)h bank o)) /\ d<=5*agents pt+2.
Proof.
 intro Shape;destruct(complete Shape)as [x [-> E]];destruct(@shared_ast A x mode h bank o)as [d [R0 H]];
 exists(choose File x []),d;split;[apply selected_operands;exact(eq_sym E)|auto].
Qed.
Print Assumptions shared.
