From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixScan.
Import ListNotations.
Set Implicit Arguments.

Definition row := (bool * list bool)%type.
Definition signal (present b:bool) : tag := if present then Some b else None.
Definition signals (p:bool) bs := map (fun b=>Lane(signal p b)) bs.
Fixpoint zip (l r:list bank):list bank :=
  match l,r with x::xs,y::ys => RadixScan.Fork None x y::zip xs ys | _,_=>[] end.
Fixpoint columns (t:rope row) :=
  match t with Leaf (b,bs)=>rev (signals b (true::bs))
  | RadixPartition.Fork l r=>zip (columns l) (columns r) end.
Definition fixed w (t:rope row) := Forall (fun x:row=>length(snd x)=w) (RadixPartition.seq_of t).
Lemma zip_length l r : length (zip l r)=Nat.min (length l) (length r).
Proof. revert r;induction l;intros [];cbn;congruence. Qed.
Lemma columns_length t : forall w,fixed w t -> length(columns t)=S w.
Proof.
  induction t as [[b bs]|l L r R];intros w F.
  - inversion F;subst;cbn [columns];unfold signals;rewrite length_rev,length_map;cbn in *;lia.
  - apply Forall_app in F as [Fl Fr];cbn [columns];rewrite zip_length,(L w Fl),(R w Fr),Nat.min_id;reflexivity.
Qed.

Inductive task :=
| Visit(t:rope row) | Key(b:bool)(bs:list bool) | Marker(b:bool)(bs:list bool)
| Bits(b:bool)(bs:list bool)(acc:list bank)
| ZLeft(l r acc:list bank) | ZRight(x:bank)(l r acc:list bank)
| ZEnd(r acc:list bank) | Reverse(xs acc:list bank)
| Returned(xs:list bank) | Parallel(a b:task) | Await(l:list bank)(r:task).
Definition busy t := match t with Returned _=>False | _=>True end.
Fixpoint tick t : task*nat := match t with
  | Visit(Leaf (b,bs))=>(Key b bs,1)
  | Visit(RadixPartition.Fork l r)=>(Parallel (Visit l) (Visit r),1)
  | Key b bs=>(Marker b bs,1)
  | Marker b bs=>(Bits b bs [Lane(signal b true)],1)
  | Bits b [] acc=>(Returned acc,1)
  | Bits b (x::bs) acc=>(Bits b bs (Lane(signal b x)::acc),1)
  | ZLeft (x::xs) r a=>(ZRight x xs r a,1)
  | ZLeft [] r a=>(ZEnd r a,1)
  | ZRight x xs (y::ys) a=>(ZLeft xs ys (RadixScan.Fork None x y::a),1)
  | ZRight _ _ [] _=>(t,0)
  | ZEnd [] a=>(Reverse a [],1)
  | ZEnd (_::_) _=>(t,0)
  | Reverse [] a=>(Returned a,1)
  | Reverse (x::xs) a=>(Reverse xs (x::a),1)
  | Returned _=>(t,0)
  | Parallel l r=>let '(v,j):=tick r in match l with Returned x=>(Await x v,1+j)
       | _=>let '(u,i):=tick l in (Parallel u v,i+j) end
  | Await x r=>match r with Returned y=>(ZLeft x y [],1)
       | _=>let '(v,j):=tick r in (Await x v,j) end end.
Inductive finishes : task -> nat -> nat -> list bank -> Prop :=
| stop x:finishes (Returned x) 0 0 x
| fired t u d w k x:busy t -> tick t=(u,k) -> finishes u d w x -> finishes t (S d) (k+w) x.

Lemma reverse_run xs acc : finishes (Reverse xs acc) (S(length xs)) (S(length xs)) (rev xs++acc).
Proof.
  revert acc;induction xs as [|x xs IH];intro acc.
  - eapply fired with (k:=1) (w:=0);[exact I|reflexivity|constructor].
  - cbn [length rev];rewrite <-app_assoc;cbn [List.app].
    eapply fired with (k:=1);[exact I|reflexivity|apply IH].
Qed.
Lemma zip_run l : forall r acc,length l=length r ->
  finishes (ZLeft l r acc) (3*length l+length acc+3) (3*length l+length acc+3)
    (rev acc++zip l r).
Proof.
  induction l as [|x xs IH];intros [|y ys] acc Size;cbn [length] in Size;try discriminate.
  - cbn [length zip Nat.mul Nat.add]. rewrite app_nil_r.
    replace (length acc+3) with (S(S(S(length acc)))) by lia.
    eapply fired with(k:=1);[exact I|reflexivity|];eapply fired with(k:=1);[exact I|reflexivity|].
    pose proof (reverse_run acc []) as Rev;rewrite app_nil_r in Rev;exact Rev.
  - specialize (IH ys (RadixScan.Fork None x y::acc) ltac:(lia)).
    cbn [rev length] in IH;rewrite <-app_assoc in IH;cbn [List.app] in IH.
    cbn [length zip].
    replace (3*S(length xs)+length acc+3) with (S(S(3*length xs+S(length acc)+3))) by lia.
    eapply fired with(k:=1);[exact I|reflexivity|];eapply fired with(k:=1);[exact I|reflexivity|exact IH].
Qed.
Lemma bits_run b bs acc :
  finishes (Bits b bs acc) (S(length bs)) (S(length bs)) (rev(signals b bs)++acc).
Proof.
  revert acc;induction bs as [|x xs IH];intro acc.
  - eapply fired with(k:=1)(w:=0);[exact I|reflexivity|constructor].
  - cbn [length signals map rev];rewrite <-app_assoc;cbn [List.app].
    eapply fired with(k:=1);[exact I|reflexivity|apply IH].
Qed.
Lemma await_busy l r : busy r ->
  tick (Await l r)=let '(u,w):=tick r in (Await l u,w).
Proof. destruct r;cbn [busy];intuition congruence. Qed.
Lemma parallel_busy l r : busy l ->
  tick (Parallel l r)=let '(v,j):=tick r in let '(u,i):=tick l in (Parallel u v,i+j).
Proof. destruct l;cbn [busy];intuition congruence. Qed.
Lemma await_run p r d w q : finishes r d w q ->
  forall dc wc xs, finishes (Await p (Returned q)) dc wc xs ->
  finishes (Await p r) (d+dc) (w+wc) xs.
Proof.
  induction 1;intros dc wc xs R;[exact R|];cbn [Nat.add];rewrite <-Nat.add_assoc.
  eapply fired;[exact I|rewrite await_busy,H0 by exact H;reflexivity|apply IHfinishes,R].
Qed.
Lemma parallel_run l r dl wl a : finishes l dl wl a ->
  forall dr wr b, finishes r dr wr b -> forall dc wc xs, finishes (Await a (Returned b)) dc wc xs ->
  exists d, finishes (Parallel l r) d (wl+wr+1+wc) xs /\ d<=Nat.max dl dr+1+dc.
Proof.
  intro L;revert r;induction L as [a|l l' dl wl kl a B T L IH];intros r dr wr b R dc wc xs End.
  - destruct R as [b|r r' dr wr kr b Br Tr R].
    + exists (S dc);split;[|cbn;lia]. eapply fired;[exact I|reflexivity|exact End].
    + exists (S(dr+dc));split;[|cbn;lia]. replace (0+(kr+wr)+1+wc) with ((1+kr)+(wr+wc)) by lia.
      eapply fired;[exact I|cbn [tick];rewrite Tr;reflexivity|apply await_run with(q:=b);assumption].
  - destruct R as [b|r r' dr wr kr b Br Tr R].
    + destruct (IH (Returned b) 0 0 b (stop b) _ _ _ End) as [d [D E]]. exists (S d);split;[|lia].
      replace (kl+wl+0+1+wc) with ((kl+0)+(wl+0+1+wc)) by lia.
      eapply fired;[exact I|rewrite parallel_busy,T by exact B;reflexivity|exact D].
    + destruct (IH r' dr wr b R _ _ _ End) as [d [D E]]. exists (S d);split;[|lia].
      replace (kl+wl+(kr+wr)+1+wc) with ((kl+kr)+(wl+wr+1+wc)) by lia.
      eapply fired;[exact I|rewrite parallel_busy,T,Tr by exact B;reflexivity|exact D].
Qed.
Theorem transpose_run t : forall width,fixed width t ->
  exists d w, finishes (Visit t) d w (columns t) /\
  d <= (RadixPartition.height t+1)*(3*width+10) /\
  w+(3*width+9) <= RadixPartition.leaves t*(4*width+13).
Proof.
  induction t as [[b bs]|l L r R];intros width Size.
  - inversion Size;subst. exists (3+S(length bs)),(3+S(length bs));split.
    + do 3(eapply fired with(k:=1);[exact I|reflexivity|]);apply bits_run.
    + cbn [RadixPartition.height RadixPartition.leaves];cbn [snd] in *;lia.
  - apply Forall_app in Size as [Sl Sr]. destruct (L width Sl) as [dl [wl [Lt [Dl Wl]]]],(R width Sr) as [dr [wr [Rt [Dr Wr]]]].
    pose proof (@columns_length l width Sl) as Nl;pose proof (@columns_length r width Sr) as Nr.
    pose proof (zip_run (columns l) (columns r) [] ltac:(lia)) as Z.
    cbn [length rev List.app] in Z;rewrite Nl in Z.
    assert (End:finishes (Await (columns l) (Returned (columns r))) (S(3*S width+0+3)) (1+(3*S width+0+3)) (zip (columns l) (columns r))).
    { eapply fired;[exact I|reflexivity|exact Z]. }
    destruct (parallel_run Lt Rt End) as [d [Run D]]. exists (S d),(1+(wl+wr+1+(1+(3*S width+0+3))));split.
    + eapply fired;[exact I|reflexivity|exact Run].
    + cbn [RadixPartition.height RadixPartition.leaves];rewrite Nat.mul_add_distr_r.
      assert (B:Nat.max dl dr<=(Nat.max (RadixPartition.height l) (RadixPartition.height r)+1)*(3*width+10)).
      { apply Nat.max_lub;[eapply Nat.le_trans;[exact Dl|]|eapply Nat.le_trans;[exact Dr|]];apply Nat.mul_le_mono_r;lia. }
      split;nia.
Qed.
Print Assumptions transpose_run.
