From Stdlib Require Import List PeanoNat NArith Bool Lia.
From PTSrk.MM0Compiler.Explicit Require Wire GroundCallWire SymbolicWire ConversionWire
  StockPlan WordPlan PublicRead Release ByteRelease.
Import ListNotations.

(** Both labels are interned, even for an inconsistent call. The target checks
    the resulting product. A reset forgets labels while retaining slot numbers. *)
Definition label (s:WordPlan.ram) k := match WordPlan.tags s k with
 | Some i=>(i,s) | None=>(WordPlan.top s,
      WordPlan.names (WordPlan.push ConversionWire.fresh s) k (WordPlan.top s)) end.
Definition finish s key a b share := if share:bool then match WordPlan.saved s key with
 | Some j=>WordPlan.push (ConversionWire.cite j a b) s
 | None=>WordPlan.ports (WordPlan.push (ConversionWire.port a b) s) key (WordPlan.top s) end
 else WordPlan.push (ConversionWire.port a b) s.
Definition issue s r := match r with StockPlan.compare share x y=>
 let '(a,t):=label s x in let '(b,u):=label t y in finish u x a b share
 | _=>WordPlan.advance s r end.
Lemma label_twice s k : let '(i,t):=label s k in label t k=(i,t).
Proof. unfold label;destruct (WordPlan.tags s k) eqn:E;[now rewrite E|].
 cbn [WordPlan.names WordPlan.tags];unfold StockPlan.put;now rewrite Nat.eqb_refl. Qed.
Lemma issue_compatible s r : StockPlan.compatible r -> issue s r=WordPlan.advance s r.
Proof. destruct r as [n|keep a b|];try reflexivity;intros ->.
 cbn [issue WordPlan.advance];pose proof (label_twice s b) as E.
 unfold label at 1 in E;unfold label at 1;destruct (WordPlan.tags s b);rewrite E;reflexivity. Qed.
Definition run rs s := fold_left issue rs s.
Lemma run_compatible rs s : Forall StockPlan.compatible rs -> run rs s=WordPlan.run s rs.
Proof. intro F;revert s;induction F;intros;[reflexivity|].
 cbn [run fold_left WordPlan.run];rewrite issue_compatible by assumption;apply IHF. Qed.
Definition emit rs :=
 let es:=WordPlan.output (run rs WordPlan.start) in
 ByteRelease.title++ByteRelease.line false++NativeWire.put_nat (N.of_nat (length es))
 (fold_left (fun tail e=>ByteRelease.entry e tail) es []).
Theorem writer rs H : emit rs=ByteRelease.file false (StockPlan.stream (StockPlan.compile rs H)).
Proof. rewrite <-(ByteRelease.writer rs H);unfold emit,ByteRelease.emit;now rewrite run_compatible. Qed.

(** The public reader checks the classifier alone at an ordinary proof port.
    At all other slots it pins both the proof bytes and the classifier bytes.
    An observed proof may have any length allowed by the stock grammar. *)
Definition code e := match e with
 | ConversionWire.plain (SymbolicWire.mark n)=>GroundCallWire.sort n
 | ConversionWire.plain SymbolicWire.fresh=>GroundCallWire.form (GroundCallWire.sort 0) (GroundCallWire.sort 0)
 | ConversionWire.plain (SymbolicWire.port a _)=>GroundCallWire.identity a
 | ConversionWire.cite j _ _=>GroundCallWire.global j end.
Definition parts e := (ByteRelease.bytes (code e) [], ByteRelease.bytes (ConversionWire.classifier e) []).
Definition packet (r: list N * list N):=fst r ++ 8%N :: snd r.
Lemma fields_append xs ys tail : ByteRelease.bytes (xs++ys) tail=
 ByteRelease.bytes xs (ByteRelease.bytes ys tail).
Proof. induction xs as [|[t|n] xs IH];cbn;congruence. Qed.
Lemma field_suffix xs tail : ByteRelease.bytes xs tail=ByteRelease.bytes xs []++tail.
Proof. induction xs as [|[t|n] rest IH];cbn [ByteRelease.bytes];try now rewrite ?IH.
 rewrite IH;apply ByteRelease.field_append. Qed.
Lemma framed e : packet (parts e)=ByteRelease.entry e [].
Proof. assert (E:ConversionWire.write e=GroundCallWire.record (code e) (ConversionWire.classifier e))
 by (destruct e as [[n| |a b]|j a b];reflexivity).
 unfold ByteRelease.entry;rewrite E;unfold GroundCallWire.record;rewrite fields_append,field_suffix.
 reflexivity. Qed.
Definition open_port e := match e with ConversionWire.plain (SymbolicWire.port _ _)=>true|_=>false end.
Definition same (a b:list N) := if list_eq_dec N.eq_dec a b then true else false.
Lemma same_eq a b : same a b=true <-> a=b.
Proof. unfold same;destruct (list_eq_dec _ _ _);intuition congruence. Qed.
Definition fits e p := snd p=snd (parts e) /\ (open_port e=true \/ fst p=fst (parts e)).
Definition pin e p := same (snd p) (snd (parts e)) &&
 (open_port e || same (fst p) (fst (parts e))).
Lemma pinned e p : pin e p=true <-> fits e p.
Proof. unfold pin,fits;now rewrite andb_true_iff,orb_true_iff,!same_eq. Qed.
Fixpoint consume es ps := match es,ps with
 | [],[]=>true | e::xs,p::ys=>pin e p && consume xs ys | _,_=>false end.
Theorem exact_eof es ps : consume es ps=true <-> Forall2 fits es ps.
Proof. revert ps;induction es;intros [|p ps];cbn [consume];
 try solve [split;[discriminate|inversion 1]|split;constructor].
 rewrite andb_true_iff,pinned,IHes;split;[intros [];constructor;assumption|inversion 1;auto]. Qed.
Definition read rs := consume (rev (WordPlan.output (run rs WordPlan.start))).
Theorem public_slots rs H ps : read rs ps=true <->
 Forall2 fits (StockPlan.stream (StockPlan.compile rs H)) ps.
Proof. unfold read;rewrite run_compatible by exact H;rewrite WordPlan.emitted with (H:=H);apply exact_eof. Qed.

(** Replacing a proof at a port cannot add or hide a public field. The reader
    recognizes the rank-zero classifier and then decodes the entire sort. *)
Definition literal (p:list N * list N) := match p with
 | (0%N::rest,[0%N;0%N])=>match ByteRelease.get rest with Some(n,[])=>[n]|_=>[] end | _=>[] end.
Lemma fixed_field e p : ByteRelease.representable e -> fits e p -> literal p=PublicRead.lit e.
Proof. destruct p as [p t],e as [[n| |a b]|j a b];unfold fits,open_port,parts;cbn [fst snd].
 - intros F [-> [D| ->]];[discriminate|]. change (match ByteRelease.get
     (NativeWire.put_nat (N.of_nat n) []) with Some(k,[])=>[k]|_=>[] end=[n]).
   now rewrite ByteRelease.get_num.
 - intros _ [-> [D| ->]];[discriminate|reflexivity].
 - intros _ [-> _];destruct p as [|x p];[reflexivity|];destruct x as [|v];[reflexivity|destruct v;reflexivity].
 - intros _ [-> [D| ->]];[discriminate|reflexivity].
Qed.
Lemma manifest_fields es ps : Forall ByteRelease.representable es -> Forall2 fits es ps ->
 flat_map literal ps=flat_map PublicRead.lit es.
Proof. intros F P;induction P;[reflexivity|];inversion F;cbn;rewrite (fixed_field x y),IHP;auto. Qed.
Theorem recovers k table rows H ps :
 let rs:=Release.common k table rows in let es:=StockPlan.stream (StockPlan.compile rs H) in
 Forall ByteRelease.representable es -> Forall PublicRead.good rows -> read rs ps=true ->
 PublicRead.read (flat_map literal ps)=Some(k,
   (if negb (SymbolicWire.total ConversionWire.D (map Release.raw rows)<=?Release.D table rows)
   then Some table else None),map (PublicRead.row_data
   (negb (SymbolicWire.total ConversionWire.D (map Release.raw rows)<=?Release.D table rows))) rows).
Proof. intros rs es F G P;apply (public_slots _ H) in P.
 rewrite (manifest_fields es ps F P);apply PublicRead.recover,G. Qed.
Print Assumptions writer.
Print Assumptions framed.
Print Assumptions public_slots.
Print Assumptions recovers.
