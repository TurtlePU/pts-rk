From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead RadixPorts RadixReplyTraversal RadixOpenPorts
 RadixScatterNextOpen RadixVerdictPorts.
From PTSrk.ExplicitPTS.research Require RadixLevelHost RadixScatterNext RadixRankPorts RadixRankBits.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive item:Set:=Bits(bs:bytes)|Tree(t:rope(bytes*bytes)).
Definition action_(q:item):action item unit bool:=match q with Bits []=>Emit true|Bits(_::tl)=>Again(Bits tl)
 |Tree(Leaf(k,v))=>ForkJobs tt(Bits k)(Bits v)|Tree(Fork l r)=>ForkJobs tt(Tree l)(Tree r)end.
Definition merge(_:unit):=andb.
Definition handle (_:item):=Form(C Erase)[].
Fixpoint rows(t:rope(bytes*bytes)):lit:=match t with
 |Leaf(k,v)=>Atom(S RadixPorts.Single)[word k;word v]|Fork l r=>Atom(S RadixPorts.Branch)[rows l;rows r]end.
Definition data(q:item):=match q with Bits bs=>word bs|Tree t=>rows t end.
Definition draw_ {A:Set}:=@draw item unit bool symbol data handle result first second A.
Lemma entered {A:Set} q(o:term symbol A):let '(u,w):=advance action_ q in stage positive table(draw_(Job q)o)w(draw_ u o).
Proof. destruct q as [[|b bs]|[[k v]|l r]];apply edge;try reflexivity;
 cbn [draw_ draw data handle action_ advance rows material encounter positive RadixPorts.positive table erase_fork c agent first kind stored map List.app load nth option_map sub_graph sub_term RAMPortGraph.up];rewrite ?raised;reflexivity. Qed.
Lemma bits_exec bs:finishes action_ merge(Job(Bits bs))(1+length bs)(1+length bs)true.
Proof. induction bs;[apply emit_run;reflexivity|eapply again_run;[reflexivity|exact IHbs]]. Qed.
Definition widths aw f(p:bytes*bytes):=length(fst p)<=aw /\ length(snd p)<=f.
Lemma run t aw f:Forall(widths aw f)(seq_of t)->exists d w,finishes action_ merge(Job(Tree t))d w true /\
 d<=3*height t+Nat.max aw f+4 /\ w+3<=(aw+f+8)*leaves t.
Proof. induction t as [[k v]|l L r R];intro W.
 - destruct(Forall_inv W)as [K V];cbn [fst snd]in K,V.
   destruct(@fork_run _ _ _ action_ merge (Tree(Leaf(k,v))) _ _ _ _ _ _ _ _ _ eq_refl (bits_exec k)(bits_exec v))as [j [P T]].
   eexists;eexists;split;[exact P|cbn [height leaves];lia].
 - apply Forall_app in W as [WL WR];destruct(L WL)as [a [b [X [A B]]]],(R WR)as [e [k [Y [E F]]]].
   destruct(@fork_run _ _ _ action_ merge (Tree(Fork l r)) _ _ _ _ _ _ _ _ _ eq_refl X Y)as [j [P T]].
   eexists;eexists;split;[exact P|cbn [height leaves];rewrite Nat.mul_add_distr_l;lia].
Qed.
Local Abbreviation sym:=RadixLevelHost.symbol.
Local Abbreviation pos:=RadixLevelHost.positive.
Local Abbreviation rules:=RadixLevelHost.table.
Local Abbreviation embed:=RadixLevelHost.verdict.
Local Abbreviation cmd:=RadixLevelHost.Verdict.
Local Abbreviation sort:=RadixLevelHost.sort.
Lemma layout {A:Set} t:@material sym A(RadixOpenPorts.lit embed(rows t))=rename sort(RadixPorts.tree t).
Proof. assert(W:forall b,@material sym A(RadixOpenPorts.lit embed(word b))=rename sort(RadixPorts.bits b)).
 { induction b;cbn [RadixOpenPorts.lit word material RadixPorts.bits rename map];rewrite ?IHb;reflexivity. }
 induction t as [[k v]|l L r R];cbn [rows RadixOpenPorts.lit material RadixPorts.tree RadixPorts.fork_term rename map];rewrite ?W,?L,?R;reflexivity. Qed.
Theorem tree {A:Set} aw f t(o:term sym A):Forall(widths aw f)(seq_of t)->
 exists d w,RAMPortTrace.path pos rules (equation(rename sort(RadixPorts.tree t))(node(cmd Erase)[o]))d w
 (equation(node(cmd(Answer true))[])o) /\ d<=3*height t+Nat.max aw f+4 /\ w+3<=(aw+f+8)*leaves t.
Proof. intro W;destruct(run t W)as [d [w [X T]]];exists d,w;split;[|exact T].
 pose proof(@installed_active _ _ embed positive pos table rules RadixLevelHost.verdict_positive RadixLevelHost.verdict_hit
 _ _ _ data handle result first second action_ merge ltac:(intros [[|a bs]|[[a b]|l r]];reflexivity) (@entered)
 ltac:(intros ? [] [];reflexivity) ltac:(intros ? [] [] [];reflexivity) A _ _ _ _ o X)as P.
 rewrite <-layout;exact P.
Qed.
Lemma archive_width aw f t:RadixScatterNext.address_width t aw->RadixRankBits.width t f->
 Forall(widths aw f)(seq_of(RadixScatterNext.archives t)) /\
 height(RadixScatterNext.archives t)=RadixRankPorts.height t /\ leaves(RadixScatterNext.archives t)=RadixRankPorts.leaves t.
Proof. induction t as [q bs s|c o a l L r R];intros X W.
 - change(length s=aw)in X;change(length bs=f)in W;split;[constructor;[unfold widths;cbn [fst snd];rewrite length_rev;lia|constructor]|auto].
 - destruct X as [X Y],W as [W Z],(L X W)as [V [H K]],(R Y Z)as [U [J N]];cbn [RadixScatterNext.archives seq_of height RadixRankPorts.height leaves RadixRankPorts.leaves];rewrite Forall_app,H,K,J,N;auto.
Qed.
Theorem discharge {A:Set} aw f t b(o:term sym A):RadixScatterNext.address_width t aw->RadixRankBits.width t f->
 exists d w,RAMPortTrace.path pos rules
 (equation(node(cmd(Answer b))[])(node(cmd Park)[rename sort(RadixPorts.tree(RadixScatterNext.archives t));o]))d w
 (equation(node(cmd(Answer b))[])o) /\ d<=3*RadixRankPorts.height t+Nat.max aw f+6 /\ w<=(aw+f+8)*RadixRankPorts.leaves t.
Proof. intros X W;destruct(@archive_width aw f t X W)as [Rows [H K]].
 destruct(@tree A aw f _ (node(cmd(Return b))[o]) Rows)as [d [w [EraseAll [D B]]]].
 change (d<=3*RadixPartition.height(RadixScatterNext.archives t)+Nat.max aw f+4)in D;change(w+3<=(aw+f+8)*RadixPartition.leaves(RadixScatterNext.archives t))in B;rewrite H in D;rewrite K in B.
 exists(1+(d+1)),(1+(w+1));split;[|lia]. eapply RAMPortTrace.step;[apply firing;destruct b;reflexivity|].
 eapply link;[exact EraseAll|apply one,firing;reflexivity].
Qed.
Print Assumptions tree.
Print Assumptions discharge.
