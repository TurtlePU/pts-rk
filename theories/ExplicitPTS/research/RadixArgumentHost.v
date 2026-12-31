From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixOperandForest RadixOperandTokenHost RadixArgumentMachine RadixArgumentRead RadixScatterNextOpen.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module H:=RadixOperandTokenHost. Module O:=RadixOperandOwner. Module A:=RadixArgumentMachine. Module R:=RadixArgumentRead.
Module M:=RadixOperandTokenMachine. Module I:=RadixOperandInstall. Module Q:=RadixOperandShare. Module P:=RadixOperandPorts. Module W:=RadixBackendWire.
Inductive ctrl:Set:=Start|Numbered|Split|Compiled|Check|Surveyed|Finish|First|Second(lo:bool)|Build(lo hi:bool)|Zero|Back(b:bool)|Pair|Park(m:bool).
Inductive label:Set:=Core(s:H.label)|Num(s:O.cmd)|Shape(s:A.cmd)|Scan(s:R.cmd)|New(s:ctrl).
Definition base k:=Core(H.base k).
Definition fromO k:=match k with O.Keep p=>base p|O.C s=>Num s end.
Definition fromA k:=match k with A.Orig p=>fromO p|A.C s=>Shape s end.
Definition fromR k:=match k with R.Orig p=>fromA p|R.C(R.Row f)=>Core(H.Eval(M.Row f))|R.C R.EndRows=>Core(H.Eval M.EndEvents)|R.C s=>Scan s end.
Definition pos k:=match k with Core s=>H.pos s|Num s=>O.pos(O.C s)|Shape s=>A.pos(A.C s)|Scan s=>R.pos(R.C s)|New Pair=>true|New _=>false end.
Definition aux k:=match k with Core s=>H.aux s|Num s=>O.aux(O.C s)|Shape s=>A.aux(A.C s)|Scan s=>R.aux(R.C s)
 |New Start|New Numbered=>3|New Split|New Surveyed|New Finish=>4|New Compiled=>5|New Check=>6|New First|New(Second _)|New(Build _ _)|New(Park _)=>3|New Pair=>2|New Zero|New(Back _)=>1 end.
Definition viewO k:=match k with Core(H.Core(Q.Old a))=>option_map O.Keep(I.view a)|Num s=>Some(O.C s)|_=>None end.
Definition viewA k:=match k with Shape s=>Some(A.C s)|_=>option_map A.Orig(viewO k)end.
Definition viewR k:=match k with Core(H.Eval(M.Row f))=>Some(R.C(R.Row f))|Core(H.Eval M.EndEvents)=>Some(R.C R.EndRows)
 |Scan(R.Row _)|Scan R.EndRows=>None|Scan s=>Some(R.C s)|_=>option_map R.Orig(viewA k)end.
Definition gate {S:Set}(view:label->option S)(j:S->label)(t:S->S->option(graph@{Set Set Set Set} S nat))(p n:label):=
 match view p,view n with Some i,Some k=>option_map(place j)(t i k)|_,_=>None end.
Definition v:=@var label nat.
Definition word_head p:=match viewO p with Some(O.Keep P.End)=>Some None|Some(O.Keep(P.Bit b))=>Some(Some b)|_=>None end.
Definition word_node {U:Set} b(t:term label U):=node(base(P.Bit b))[t].
Definition handoff(x y:H.label):option(graph label nat):=match y,x with H.New(H.Archive m),H.Eval M.Cons=>
 Some(equation(v 0)(node(New First)[v 1;v 2;node(New(Park m))[v 3;v 4;v 5]]))|_,_=>None end.
Definition table(p n:label):option(graph label nat):= match n with
 |Core y=>match p with Core x=>match H.table x y with Some g=>Some(place Core g)|None=>handoff x y end|_=>None end
 |Num _=>gate viewO fromO O.table p n|Shape _=>gate viewA fromA A.table p n|Scan _=>gate viewR fromR R.table p n
 |New Start=>match p with Num O.Digits=>Some(equation(v 2)(node(Num O.Assign)[v 0;node(New Numbered)[v 1;v 3;v 4]]))|_=>None end
 |New Numbered=>match p with Num O.Done=>Some(equation(v 2)(node(Num(O.Tick false))[node(New Split)[v 0;v 1;v 3;v 4]]))|_=>None end
 |New Split=>match p with Num O.Digits=>Some(equation(node(Shape(A.Fetch A.File))[v 2;node(Shape A.End)[]])
  (node(Shape A.Resume)[node(Shape A.Nil)[];node(Shape A.Nil)[];node(New Compiled)[v 0;v 1;v 3;v 4;v 5]]))|_=>None end
 |New Compiled=>match p with Shape A.Result=>Some(equation(v 0)(node(New Check)[v 1;v 2;v 3;v 4;v 5;v 6]))|_=>None end
 |New Check=>match p with Shape A.Nil=>Some(equation(v 0)(node(Scan R.Forest)[v 1;node(Core(H.Eval M.EndEvents))[];node(Scan R.EndMap)[];
  node(New Surveyed)[v 2;v 3;v 4;v 5]]))|_=>None end
 |New Surveyed=>match p with Scan R.Result=>Some(equation(v 0)(node(Core(H.Eval M.Run))[v 3;v 5;node(New Finish)[v 1;v 4;v 2;v 6]]))|_=>None end
 |New First=>match word_head p with Some(Some b)=>Some(equation(v 0)(node(New(Second b))[v 1;v 2;v 3]))|_=>None end
 |New(Second lo)=>match word_head p with Some(Some hi)=>Some(equation(v 0)(node(New Zero)[node(New(Build lo hi))[v 1;v 2;v 3]]))|_=>None end
 |New Zero=>match word_head p with Some None=>Some(equation(node(New Pair)[node(base P.End)[];node(base P.End)[]])(v 0))
 |Some(Some b)=>Some(equation(v 0)(node(New Zero)[node(New(Back b))[v 1]]))|_=>None end
 |New(Back b)=>match p with New Pair=>Some(equation(node(New Pair)[word_node b(v 0);word_node false(v 1)])(v 2))|_=>None end
 |New(Build lo hi)=>match p with New Pair=>Some(equation(v 1)(node(Num(O.Tick false))[node(New Start)[v 3;node(Core(H.Eval M.Cons))[word_node lo(word_node hi(v 0));v 2];v 4]]))|_=>None end
 |New Finish|New Pair|New(Park _)=>None end.
Lemma oref k:viewO(fromO k)=Some k. Proof. destruct k;[unfold viewO,fromO,base,H.base;rewrite I.reflected|];reflexivity. Qed.
Lemma aref k:viewA(fromA k)=Some k.
Proof. destruct k as [k|k];[destruct k;cbn [fromA fromO viewA];rewrite oref||idtac|];try reflexivity.
 unfold fromA,fromO,base,H.base,viewA,viewO;rewrite I.reflected;reflexivity. Qed.
Lemma rref k:viewR(fromR k)=Some k.
Proof. destruct k as [k|k];[destruct k as [k|k];[destruct k|]|destruct k];try reflexivity;
 unfold fromR,fromA,fromO,base,H.base,viewR,viewA,viewO;rewrite I.reflected;reflexivity. Qed.
Lemma oinv x k:viewO x=Some k->fromO k=x.
Proof. destruct x as [x|x|x|x|x];try destruct x;cbn [viewO];try discriminate;try(intros E;injection E as <-;reflexivity).
 destruct s;try discriminate;destruct(I.view k0)eqn:Z;try discriminate;intros E;injection E as <-;unfold fromO,base,H.base;rewrite(I.faithful _ Z);reflexivity. Qed.
Lemma ainv x k:viewA x=Some k->fromA k=x.
Proof. destruct x as [x|x|x|x|x];cbn [viewA];try(intros E;injection E as <-;reflexivity);
 match goal with |-context[option_map _ ?q] => destruct q eqn:Z end;try discriminate;intros E;injection E as <-;apply oinv in Z;exact Z. Qed.
Lemma rinv x k:viewR x=Some k->fromR k=x.
Proof. destruct x as [x|x|x|x|x];try destruct x;try destruct s;cbn [viewR];try discriminate;try(intros E;injection E as <-;reflexivity);
 match goal with |-context[option_map _ ?q]=>destruct q eqn:Z end;try discriminate;intros E;injection E as <-;apply ainv in Z;exact Z. Qed.
Lemma opol k:pos(fromO k)=O.pos k. Proof. destruct k;[apply I.polar|reflexivity]. Qed.
Lemma oaux k:aux(fromO k)=O.aux k. Proof. destruct k;[apply I.ports|reflexivity]. Qed.
Lemma apol k:pos(fromA k)=A.pos k. Proof. destruct k;[apply opol|reflexivity]. Qed.
Lemma aaux k:aux(fromA k)=A.aux k. Proof. destruct k;[apply oaux|reflexivity]. Qed.
Lemma rpol k:pos(fromR k)=R.pos k. Proof. destruct k;[apply apol|destruct c];reflexivity. Qed.
Lemma raux k:aux(fromR k)=R.aux k. Proof. destruct k;[apply aaux|destruct c];reflexivity. Qed.
Lemma ohit p n g:O.table p n=Some g->table(fromO p)(fromO n)=Some(place fromO g).
Proof. intro H0;destruct n as [n|n].
 { destruct p as [p|p];destruct p;repeat match goal with d:RadixOperandForest.T.degree|-_=>destruct d end;discriminate. }
 change(gate viewO fromO O.table(fromO p)(fromO(O.C n))=Some(place fromO g));unfold gate;rewrite !oref,H0;reflexivity. Qed.
Lemma ahit p n g:A.table p n=Some g->table(fromA p)(fromA n)=Some(place fromA g).
Proof. intro H0;destruct n as [n|n].
 { destruct p as [p|p];destruct p;try destruct k;try destruct c;try destruct op;discriminate. }
 change(gate viewA fromA A.table(fromA p)(fromA(A.C n))=Some(place fromA g));unfold gate;rewrite !aref,H0;reflexivity. Qed.
Lemma rhit p n g:R.table p n=Some g->table(fromR p)(fromR n)=Some(place fromR g).
Proof. intro H0;pose proof(@R.signature _ _ _ H0)as [_ [N _]];destruct n as [n|n].
 { destruct p as [p|p];destruct p;try destruct k;try destruct c;try destruct k;discriminate. }
 destruct n;try discriminate;match type of H0 with R.table _ ?nn=Some _=>change(gate viewR fromR R.table(fromR p)(fromR nn)=Some(place fromR g))end;
 unfold gate;rewrite !rref,H0;reflexivity. Qed.
Definition valid p n g:=pos p=true /\pos n=false /\Permutation.Permutation(free_names g)(seq 0(aux p+aux n)) /\bound_linear g /\graph_arity aux g=true /\size g<=12.
Lemma gate_ok {S:Set}(j:S->label)(z:label->option S)(po:S->bool)(a:S->nat)t b:
 (forall x k,z x=Some k->j k=x)->(forall x,pos(j x)=po x)->(forall x,aux(j x)=a x)->rules_well_formed po a t b->b<=12->
 forall p n g,gate z j t p n=Some g->valid p n g.
Proof. intros Inv Pol Arity Rules Fit p n g;unfold gate;destruct(z p)eqn:X,(z n)eqn:Y;try discriminate;destruct(t s s0)eqn:T0;try discriminate;
 intro H0;injection H0 as <-;rewrite <-(Inv _ _ X),<-(Inv _ _ Y);
 destruct(@embedded _ _ j po pos a aux t b _ _ _ Pol Arity Rules T0)as [U [N [W0 [D0 [A0 L0]]]]];unfold valid;repeat split;try assumption;lia. Qed.
Definition checked p n:=match table p n with None=>true|Some g=>
 pos p &&negb(pos n)&&NetNativeRules.conserved(free_names g)(seq 0(aux p+aux n))&&NetPortNative.bound_ok g&&graph_arity aux g&&(size g<=?12)end.
Lemma checked_valid p n g:checked p n=true->table p n=Some g->valid p n g.
Proof. unfold checked,valid;intros C0 E0;rewrite E0,!andb_true_iff,negb_true_iff,Nat.leb_le in C0;
 destruct C0 as [[[[[P0 N] F] B0] A0] L0];repeat split;auto using NetNativeRules.conservation,NetPortNative.internal_ok. Qed.
Lemma head_bit p b:word_head p=Some(Some b)->p=base(P.Bit b).
Proof. unfold word_head;destruct(viewO p)as [[j|c]|]eqn:Z;try discriminate;destruct j;try discriminate;intro E;injection E as <-;symmetry;apply(oinv _ Z). Qed.
Lemma head_end p:word_head p=Some None->p=base P.End.
Proof. unfold word_head;destruct(viewO p)as [[j|c]|]eqn:Z;try discriminate;destruct j;try discriminate;intros _;symmetry;apply(oinv _ Z). Qed.
Lemma core_hit p n g:H.table p n=Some g->table(Core p)(Core n)=Some(place Core g).
Proof. intro H0;cbn [table];now rewrite H0. Qed.
Lemma handed x y g:handoff x y=Some g->exists m,x=H.Eval M.Cons /\y=H.New(H.Archive m).
Proof. destruct x,y;try destruct s;try destruct s0;try destruct s1;try discriminate;eauto. Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros p n g;change(table p n=Some g->valid p n g);destruct n as[n|n|n|n|n].
 - destruct p as[p|p|p|p|p];try discriminate;cbn [table];destruct(H.table p n)eqn:Z;intro E.
   + injection E as <-;exact(@embedded _ _ Core H.pos pos H.aux aux H.table 12 _ _ _ (fun _=>eq_refl)(fun _=>eq_refl)H.signature Z).
   + destruct(handed _ _ E)as [m [-> ->]];eapply checked_valid;[reflexivity|exact E].
 - apply(@gate_ok _ fromO viewO O.pos O.aux O.table 4 oinv opol oaux O.signature ltac:(lia)).
 - apply(@gate_ok _ fromA viewA A.pos A.aux A.table 9 ainv apol aaux A.signature ltac:(lia)).
 - apply(@gate_ok _ fromR viewR R.pos R.aux R.table 7 rinv rpol raux R.signature ltac:(lia)).
 - destruct n;try solve[destruct p;try discriminate;destruct s;try discriminate;apply checked_valid;reflexivity].
   all:intro H0;cbn [table]in H0;destruct(word_head p)as [[b|]|]eqn:Z;try discriminate;
   first[apply head_bit in Z|apply head_end in Z];subst p. all:eapply checked_valid;[reflexivity|exact H0].
Qed.
Lemma transfer {S U V:Set}(j:S->label)(f:U->term label V)(a:S->bool)(t:S->S->option(graph@{Set Set Set Set} S nat)):
 (forall s,pos(j s)=a s)->(forall p n g,t p n=Some g->table(j p)(j n)=Some(place j g))->
 forall g u d b,W.path a t g d b u->W.path pos table(graft j f g)d b(graft j f u).
Proof. intros Pos Rules g u d b X;induction X as [g|g u v d b h Hit Tail IH].
 - apply W.idle.
 - eapply W.step;[|exact IH];destruct Hit as [l r rhs E0].
 apply W.firing;apply(@RadixScatterNextOpen.graft_hit _ _ j a pos t table Pos Rules U V f _ _ _ E0). Qed.
Print Assumptions signature.
