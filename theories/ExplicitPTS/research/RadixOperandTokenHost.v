From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits RAMPortGraph RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest RadixOperandEvents RadixOperandScalar.
From PTSrk.ExplicitPTS.research Require RadixOperandShare RadixOperandEventPorts RadixOperandTokenMachine RadixScatterNextOpen.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module Q:=RadixOperandShare. Module E:=RadixOperandEventPorts. Module M:=RadixOperandTokenMachine. Module P:=RadixOperandPorts.
Module X:=RadixOperandScalarPorts. Module W:=RadixBackendWire. Module I:=RadixOperandInstall. Module D:=RadixOperandCopy.
Inductive ctrl:Set:=Config|Load(m:bool)|Collect|Start|Archive(m:bool).
Inductive label:Set:=Core(s:Q.label)|Visit(s:E.cmd)|Num(s:X.symbol)|Eval(s:M.cmd)|New(s:ctrl).
Definition base k:=Core(Q.Old(I.from k)).
Definition fromE s:=match s with E.Keep k=>base k|E.C(E.Row k)=>Eval(M.Row k)|E.C(E.Shift b)=>Eval(M.Shift b)
 |E.C E.EndEvents=>Eval M.EndEvents|E.C e=>Visit e end.
Definition fromX s:=match s with X.End=>base P.End|X.Bit b=>base(P.Bit b)|_=>Num s end.
Definition fromM s:=match s with M.Alu k=>fromX k|M.C c=>Eval c end.
Definition viewE s:=match s with Core(Q.Old a)=>option_map E.Keep(I.view a)
 |Visit(E.Row _)|Visit(E.Shift _)|Visit E.EndEvents=>None|Visit e=>Some(E.C e)
 |Eval(M.Row k)=>Some(E.C(E.Row k))|Eval(M.Shift b)=>Some(E.C(E.Shift b))|Eval M.EndEvents=>Some(E.C E.EndEvents)|_=>None end.
Definition word_view s:=match s with P.End=>Some X.End|P.Bit b=>Some(X.Bit b)|_=>None end.
Definition viewM s:=match s with Core(Q.Old a)=>match I.view a with Some p=>option_map M.Alu(word_view p)|_=>None end
 |Num X.End|Num(X.Bit _)=>None|Num k=>Some(M.Alu k)|Eval c=>Some(M.C c)|_=>None end.
Definition pos k:=match k with Core x=>Q.pos x|Visit e=>E.pos(E.C e)|Num x=>X.pos x|Eval m=>M.pos(M.C m)|New Config=>true|_=>false end.
Definition aux k:=match k with Core x=>Q.aux x|Visit e=>E.aux(E.C e)|Num x=>X.aux x|Eval m=>M.aux(M.C m)
 |New(Load _)|New(Archive _)=>4|_=>2 end.
Definition ev p n:=match viewE p,viewE n with Some i,Some j=>option_map(place fromE)(E.table i j)|_,_=>None end.
Definition val p n:=match viewM p,viewM n with Some i,Some j=>option_map(place fromM)(M.table i j)|_,_=>None end.
Definition v:=@var label nat.
Definition table(p n:label):option(graph label nat):= match n with
 |Core(Q.Local(Q.Saved m))=>match p with
   |Core(Q.Old(I.Op P.Nil))=>Some(equation(v 3)(node(New(Load m))[node(base(P.C P.Nil))[];v 0;v 1;v 2]))
   |Core(Q.Old(I.Op(P.Saved b)))=>Some(equation(v 5)(node(New(Load m))[node(base(P.C(P.Saved b)))[v 0;v 1];v 2;v 3;v 4]))|_=>None end
 |Core y=>match p with Core x=>option_map(place Core)(Q.table x y)|_=>None end
 |Visit _=>ev p n|Eval _|Num _=>val p n
 |New(Load m)=>match p with New Config=>Some(equation(v 2)(node(Visit E.Scan)[node(Eval M.EndEvents)[];
   node(New Collect)[v 0;node(New(Archive m))[v 3;v 4;v 5;v 1]]]))|_=>None end
 |New Collect=>match p with
  |Eval(M.Row k)=>Some(equation(v 2)(node(Core(Q.Copy D.Clone))[node(New Start)[node(Eval(M.Row k))[v 0;v 1];v 3]]))
  |Eval(M.Shift b)=>Some(equation(v 1)(node(Core(Q.Copy D.Clone))[node(New Start)[node(Eval(M.Shift b))[v 0];v 2]]))
  |Eval M.EndEvents=>Some(equation(v 0)(node(Core(Q.Copy D.Clone))[node(New Start)[node(Eval M.EndEvents)[];v 1]]))|_=>None end
 |New Start=>match p with Core(Q.Copy D.Pair)=>Some(equation(v 2)(node(Eval M.Run)[v 0;
  node(Eval M.Cons)[node(fromX(X.Bit true))[node(fromX(X.Bit false))[v 1]];node(Eval M.Nil)[]];v 3]))|_=>None end
 |New _=>None end.
Lemma eref k:viewE(fromE k)=Some k. Proof. destruct k;[unfold viewE,fromE,base;rewrite I.reflected|destruct c];reflexivity. Qed.
Lemma mref k:viewM(fromM k)=Some k. Proof. destruct k;[destruct k|];reflexivity. Qed.
Lemma einv x k:viewE x=Some k->fromE k=x.
Proof. destruct x as [x|x|x|x|x];try destruct x;cbn [viewE];try discriminate;try (intros E0;injection E0 as <-;reflexivity).
 destruct(I.view k0)eqn:Z;try discriminate;intro E0;injection E0 as <-;unfold fromE,base;rewrite(I.faithful _ Z);reflexivity. Qed.
Lemma minv x k:viewM x=Some k->fromM k=x.
Proof. destruct x as [x|x|x|x|x];try destruct x;cbn [viewM];try discriminate;try(intros E0;injection E0 as <-;reflexivity).
 destruct(I.view k0)eqn:Z;try discriminate;destruct s;intro E0;try discriminate;injection E0 as <-;cbn [fromM fromX];unfold base;rewrite(I.faithful _ Z);reflexivity. Qed.
Lemma epolar k:pos(fromE k)=E.pos k. Proof. destruct k;[apply I.polar|destruct c];reflexivity. Qed.
Lemma eports k:aux(fromE k)=E.aux k. Proof. destruct k;[apply I.ports|destruct c];reflexivity. Qed.
Lemma mpolar k:pos(fromM k)=M.pos k. Proof. destruct k;[destruct k|];reflexivity. Qed.
Lemma mports k:aux(fromM k)=M.aux k. Proof. destruct k;[destruct k|];reflexivity. Qed.
Lemma core_hit p n g:Q.table p n=Some g->table(Core p)(Core n)=Some(place Core g).
Proof. destruct n as [n|n|n];try destruct n;try discriminate;unfold table;intros H;rewrite H;reflexivity. Qed.
Lemma ev_hit p n g:E.table p n=Some g->table(fromE p)(fromE n)=Some(place fromE g).
Proof. intro H;assert(N:n=E.C E.Scan \/ (exists b,n=E.C(E.Visit b)) \/ n=E.C E.Resume).
 { destruct n as [n|n];[|destruct n;auto;eauto];destruct p as [p|p];destruct p;try destruct k;try destruct d;try destruct shift;try discriminate. all:repeat match goal with d:T.degree|-_=>destruct d|b:bool|-_=>destruct b|k:P.cmd|-_=>destruct k end;discriminate. }
 destruct N as [->|[[b ->]| ->]];match type of H with E.table _ ?u=Some _=>change(ev(fromE p)(fromE u)=Some(place fromE g))end;unfold ev;rewrite !eref,H;reflexivity. Qed.
Lemma val_hit p n g:M.table p n=Some g->table(fromM p)(fromM n)=Some(place fromM g).
Proof. intro H;pose proof(@M.signature _ _ _ H)as [_ [N _]];
 destruct n as [n|n];[destruct n;try discriminate|];match type of H with M.table _ ?u=Some _=>change(val(fromM p)(fromM u)=Some(place fromM g))end;unfold val;rewrite !mref,H;reflexivity. Qed.
Definition valid p n g:=pos p=true /\pos n=false /\Permutation.Permutation(free_names g)(seq 0(aux p+aux n)) /\bound_linear g /\graph_arity aux g=true /\size g<=12.
Lemma ev_ok p n g:ev p n=Some g->valid p n g.
Proof. unfold ev;destruct(viewE p)eqn:X0,(viewE n)eqn:Y;try discriminate;destruct(E.table s s0)eqn:Z;try discriminate;
 intro H0;injection H0 as <-;rewrite <-(einv _ X0),<-(einv _ Y).
 destruct(@embedded _ _ fromE E.pos pos E.aux aux E.table 4 _ _ _ epolar eports E.signature Z)as [U [N [W0 [D0 [A H]]]]];unfold valid;repeat split;try assumption;lia. Qed.
Lemma val_ok p n g:val p n=Some g->valid p n g.
Proof. unfold val;destruct(viewM p)eqn:X0,(viewM n)eqn:Y;try discriminate;destruct(M.table s s0)eqn:Z;try discriminate;
 intro H0;injection H0 as <-;rewrite <-(minv _ X0),<-(minv _ Y).
 destruct(@embedded _ _ fromM M.pos pos M.aux aux M.table 5 _ _ _ mpolar mports M.signature Z)as [U [N [W0 [D0 [A H]]]]];unfold valid;repeat split;try assumption;lia. Qed.
Definition checked p n:=match table p n with None=>true|Some g=>
 pos p &&negb(pos n)&&NetNativeRules.conserved(free_names g)(seq 0(aux p+aux n))&&NetPortNative.bound_ok g&&graph_arity aux g&&(size g<=?12)end.
Lemma checked_valid p n g:checked p n=true->table p n=Some g->valid p n g.
Proof. unfold checked,valid;intros C0 E0;rewrite E0,!andb_true_iff,negb_true_iff,Nat.leb_le in C0;
 destruct C0 as [[[[[P0 N] F] B0] A] L];repeat split;auto using NetNativeRules.conservation,NetPortNative.internal_ok. Qed.
Lemma inherited_ok p n g:option_map(place Core)(Q.table p n)=Some g->valid(Core p)(Core n)g.
Proof. destruct(Q.table p n)eqn:Z;try discriminate;intros Eq;injection Eq as <-;
 exact(@embedded _ _ Core Q.pos pos Q.aux aux Q.table 12 _ _ _ (fun _=>eq_refl)(fun _=>eq_refl)Q.signature Z). Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros p n g;change(table p n=Some g->valid p n g).
 destruct n as [n|n|n|n|n];[|apply ev_ok|apply val_ok|apply val_ok|].
 - destruct n as [n|n|n];try destruct n;destruct p as [p|p|p|p|p];try discriminate;try apply inherited_ok.
   destruct p as [p|p|p];try discriminate;destruct p as [p|p];try discriminate;destruct p;try discriminate;apply checked_valid;reflexivity.
 - destruct n;destruct p as [p|p|p|p|p];try discriminate;destruct p;try discriminate;try apply checked_valid;try reflexivity.
   destruct k;reflexivity.
Qed.
Lemma transfer {S A B:Set}(j:S->label)(f:A->term label B)(a:S->bool)(t:S->S->option(graph@{Set Set Set Set} S nat)):
 (forall s,pos(j s)=a s)->(forall p n g,t p n=Some g->table(j p)(j n)=Some(place j g))->
 forall g u d b,W.path a t g d b u->W.path pos table(graft j f g)d b(graft j f u).
Proof. intros Pos Rules g u d b H;induction H;[constructor|];eapply W.step;[|exact IHpath];destruct H as [l r rhs X0].
 apply W.firing;apply(@RadixScatterNextOpen.graft_hit _ _ j a pos t table Pos Rules A B f _ _ _ X0). Qed.
Print Assumptions signature.
