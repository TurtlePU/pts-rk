From Stdlib Require Import List PeanoNat NArith Bool Lia.
From PTSrk.MM0Compiler.Explicit Require ByteRelease DispatchIO PublicRead.
Import ListNotations.

(** Obligations on the cursor. Every step consumes a physical octet or one
    canonical Nat. An ordinary tree is prefix coded, and a proof is a sequence
    of postfix instructions terminated by 8. Its classifier follows directly. *)
Inductive task := proof | raw | trail | number.
Definition tags t (c:N) : option (list task) := match t with
| proof=>match c with
 | 0%N|1%N|5%N|7%N=>Some[number;proof] | 2%N=>Some[raw;raw;proof]
 | 3%N=>Some[raw;proof] | 4%N=>Some[proof] | 6%N=>Some[raw;trail;raw;trail;proof]
 | 8%N=>Some[] | _=>None end
| raw=>match c with 0%N|1%N|5%N=>Some[number] |2%N|3%N|4%N=>Some[raw;raw]|_=>None end
| trail=>if (c=?0)%N then Some[] else Some[number;raw;trail]
| number=>None end.
Definition field n := NativeWire.put_nat (N.of_nat n) [].
Definition next t (xs:list N) : option (nat*list task*list N) := match t with
| number=>match ByteRelease.get xs with Some(n,_)=>option_map (fun rest=>(length (field n),[],rest))
           (ByteRelease.drop (field n) xs) |None=>None end
| _=>match xs with c::rest=>option_map (fun q=>(1,q,rest)) (tags t c)|[]=>None end end.

Inductive piece : task->list N->list task->Prop :=
| digit n : ByteRelease.fits n -> piece number (field n) []
| opcode t c q : tags t c=Some q -> piece t [c] q.
Lemma next_sound t xs w q tail : next t xs=Some(w,q,tail) ->
 exists front,xs=front++tail /\ length front=w /\ piece t front q.
Proof.
 assert (tagcase:forall t c rest,
   option_map (fun q=>(1,q,rest)) (tags t c)=Some(w,q,tail) ->
   exists front,c::rest=front++tail /\ length front=w /\ piece t front q).
 { intros k c r;destruct (tags k c) eqn:E;intros H;inversion H;subst.
   exists [c];auto using opcode. }
 destruct t;try (destruct xs as [|c rest];[discriminate|apply tagcase]).
 cbn [next].
 destruct (ByteRelease.get xs) as [[n r]|] eqn:G;[|discriminate].
 destruct (ByteRelease.drop (field n) xs) as [s|] eqn:D;intros H;inversion H;subst.
 exists (field n);split;[now apply ByteRelease.drop_spec|];split;[reflexivity|constructor].
 unfold ByteRelease.get,NativeWire.get_nat in G;destruct (NativeWire.take_field NativeWire.groups 0 xs) as [[[v len] rest]|];try discriminate.
 destruct (_ && _) eqn:T;inversion G;subst. apply andb_true_iff in T as [T _].
 unfold ByteRelease.fits;now rewrite N2Nat.id. Qed.
Lemma get_field n tail : ByteRelease.fits n -> ByteRelease.get (field n++tail)=Some(n,tail).
Proof. intro F;unfold field;rewrite <-ByteRelease.num_tail;now apply ByteRelease.get_num. Qed.
Lemma next_complete t front q : piece t front q -> forall tail,
 next t (front++tail)=Some(length front,q,tail).
Proof. induction 1;intro tail.
 - cbn [next];rewrite get_field by assumption;rewrite (proj2 (ByteRelease.drop_spec _ _ _) eq_refl);reflexivity.
 - destruct t;cbn [next List.app];rewrite ?H;auto;discriminate.
Qed.
Inductive spelling : list task->list N->Prop :=
| done : spelling [] []
| more t ts front q rest : piece t front q -> spelling (q++ts) rest -> spelling (t::ts) (front++rest).
Lemma positive t x q : piece t x q -> 0<length x.
Proof. destruct 1;[unfold field,NativeWire.put_nat;rewrite ByteRelease.field_size;
 unfold NativeWire.order;repeat match goal with |-context[if ?b then _ else _]=>destruct b end;cbn;lia|cbn;lia]. Qed.
Fixpoint walk fuel ts xs used := match ts with []=>Some(used,xs)|t::ts=>
 match fuel with 0=>None |S f=>match next t xs with None=>None|Some(w,q,r)=>walk f (q++ts) r (used+w) end end end.
Lemma walk_sound f ts xs used w tail : walk f ts xs used=Some(w,tail) ->
 exists front,xs=front++tail /\ w=used+length front /\ spelling ts front.
Proof. revert ts xs used;induction f;intros [|t ts] xs used H;cbn [walk] in H;
 try (inversion H;subst;exists [];cbn;split;[reflexivity|split;[lia|constructor]]).
 - discriminate.
 - destruct (next t xs) as [[[k q] r]|] eqn:E;[|discriminate].
   destruct (next_sound _ _ _ _ _ E) as [x [-> [<- P]]], (IHf _ _ _ H) as [y [-> [-> S]]].
   exists (x++y);rewrite length_app,app_assoc;split;[reflexivity|split;[lia|econstructor;eauto]].
Qed.
Lemma walk_complete ts front : spelling ts front -> forall tail used fuel,
 length front<=fuel -> walk fuel ts (front++tail) used=Some(used+length front,tail).
Proof. induction 1 as [|t ts x q y P S IH];intros tail used f L.
 - destruct f;cbn;now rewrite Nat.add_0_r.
 - pose proof (positive _ _ _ P);rewrite length_app in *;destruct f;[lia|].
   cbn [walk];rewrite <-app_assoc,(next_complete _ _ _ P),IH by lia;f_equal;f_equal;lia.
Qed.
Definition split (t:task) f xs := match walk f [t] xs 0 with Some(n,r)=>Some(firstn n xs,r)|_=>None end.
Lemma splits t f xs front tail : split t f xs=Some(front,tail) ->
 xs=front++tail /\ spelling [t] front.
Proof. unfold split;destruct (walk f [t] xs 0) as [[n r]|] eqn:W;try discriminate;intros [= <- <-].
 destruct (walk_sound _ _ _ _ _ _ W) as [x [-> [-> P]]];cbn;rewrite firstn_app,Nat.sub_diag,firstn_all,app_nil_r;auto. Qed.
Lemma splits_written t f front tail : spelling [t] front -> length front<=f ->
 split t f (front++tail)=Some(front,tail).
Proof. intros P L;unfold split;rewrite (walk_complete _ _ P) by exact L;cbn;
 rewrite firstn_app,Nat.sub_diag,firstn_all,app_nil_r;reflexivity. Qed.
Definition framed p := spelling [proof] (fst p++[8%N]) /\ spelling [raw] (snd p).
Definition reverse {A} (xs:list A):=rev_append xs [].
Lemma reversed {A} (xs:list A) : reverse xs=rev xs.
Proof. unfold reverse;rewrite rev_append_rev,app_nil_r;reflexivity. Qed.
Definition one fuel xs := match split proof fuel xs with
 |Some(p,leftover)=>match reverse p with c::back=>if (c=?8)%N then option_map
    (fun '(ty,r)=>((reverse back,ty),r)) (split raw fuel leftover) else None|_=>None end|_=>None end.
Lemma one_exact f xs p r : one f xs=Some(p,r) -> xs=DispatchIO.packet p++r /\ framed p.
Proof. unfold one;destruct (split proof f xs) as [[code rest]|] eqn:P;try discriminate.
 rewrite reversed;destruct (rev code) as [|c back] eqn:E;try discriminate.
 destruct (N.eqb_spec c 8);[subst c|discriminate].
 destruct (split raw f rest) as [[ty z]|] eqn:T;intros H;inversion H;subst.
 apply (f_equal (@rev N)) in E;rewrite rev_involutive in E.
 apply splits in P as [-> P];apply splits in T as [-> T];subst code.
 rewrite reversed;unfold DispatchIO.packet,framed;cbn in *;repeat rewrite <-app_assoc;auto. Qed.
Lemma one_written f p r : framed p -> length (DispatchIO.packet p)<=f ->
 one f (DispatchIO.packet p++r)=Some(p,r).
Proof. destruct p as [code ty];unfold framed,DispatchIO.packet;cbn [fst snd];intros [P T] L.
 replace ((code++8%N::ty)++r) with ((code++[8%N])++(ty++r)) by (rewrite <-!app_assoc;reflexivity).
 unfold one;rewrite (splits_written _ _ _ _ P) by (rewrite length_app in *;cbn in *;lia).
 rewrite reversed,rev_app_distr;cbn [rev List.app].
 change (option_map (fun '(t,rest)=>((reverse (rev code),t),rest))
   (split raw f (ty++r))=Some(code,ty,r)).
 rewrite reversed,rev_involutive,(splits_written _ _ _ _ T) by (rewrite length_app in L;cbn in L;lia).
 reflexivity. Qed.
Fixpoint records n fuel xs acc:=match n with
| 0=>match xs with []=>Some(rev_append acc [])|_=>None end
| S k=>match one fuel xs with Some(p,r)=>records k fuel r (p::acc)|None=>None end end.
Lemma record_sound n f xs acc ps : records n f xs acc=Some ps ->
 exists es,ps=rev_append acc es /\ n=length es /\ Forall framed es /\ xs=flat_map DispatchIO.packet es.
Proof. revert xs acc;induction n;intros xs acc.
 - destruct xs;cbn [records];[intros [= <-];exists [];repeat split;constructor|discriminate].
 - cbn [records];destruct (one f xs) as [[p r]|] eqn:P;[|discriminate].
   intro H;destruct (IHn _ _ H) as [es [-> [-> [F ->]]]];apply one_exact in P as [-> P].
   exists (p::es);repeat split;auto. Qed.
Lemma records_written es : Forall framed es -> forall fuel acc,
 length (flat_map DispatchIO.packet es)<=fuel ->
 records (length es) fuel (flat_map DispatchIO.packet es) acc=Some(rev_append acc es).
Proof. induction 1;intros;[reflexivity|];cbn [length records flat_map];rewrite one_written by
 (auto;cbn [flat_map] in *;rewrite length_app in *;lia).
 rewrite IHForall;[reflexivity|cbn [flat_map] in *;rewrite length_app in *;lia]. Qed.
Fixpoint count_from {A} (xs:list A) n := match xs with []=>n|_::r=>count_from r (S n) end.
Lemma count_exact {A} (xs:list A) n : count_from xs n=n+length xs.
Proof. revert n;induction xs;intro n;cbn;[lia|rewrite IHxs;lia]. Qed.
Definition body xs := match ByteRelease.get xs with Some(n,r)=> if n=?0 then None else
 match ByteRelease.drop (field n) xs with Some(s)=>records n (count_from s 0) s []|_=>None end|_=>None end.
Definition read xs := match ByteRelease.drop ByteRelease.title xs with Some(r)=>
 match ByteRelease.drop (ByteRelease.line false) r with Some(s)=>body s|None=>
 match ByteRelease.drop (ByteRelease.line true) r with Some(s)=>body s|None=>None end end|_=>None end.
Definition file cr ps:=ByteRelease.title++ByteRelease.line cr++field (length ps)++flat_map DispatchIO.packet ps.
Lemma body_exact xs ps : body xs=Some ps -> xs=field (length ps)++flat_map DispatchIO.packet ps /\ ps<>[] /\ Forall framed ps.
Proof. unfold body;destruct (ByteRelease.get xs) as [[k r]|];try discriminate.
 destruct (Nat.eqb_spec k 0);[discriminate|];destruct (ByteRelease.drop (field k) xs) as [s|] eqn:D;try discriminate.
 intro H;destruct (record_sound _ _ _ _ _ H) as [es [-> [-> [F E]]]];apply ByteRelease.drop_spec in D;subst;cbn;split;auto;split;auto;intro N;subst;contradiction. Qed.
Theorem accepted xs ps : read xs=Some ps -> exists cr,
 xs=file cr ps /\ ps<>[] /\ Forall framed ps.
Proof. unfold read;destruct (ByteRelease.drop ByteRelease.title xs) as [r|] eqn:D;try discriminate;apply ByteRelease.drop_spec in D;subst.
 destruct (ByteRelease.drop (ByteRelease.line false) r) as [s|] eqn:L.
 - intro H;apply ByteRelease.drop_spec in L;apply body_exact in H as [-> H];subst;exists false;auto.
 - destruct (ByteRelease.drop (ByteRelease.line true) r) as [s|] eqn:C;try discriminate.
   intro H;apply ByteRelease.drop_spec in C;apply body_exact in H as [-> H];subst;exists true;auto. Qed.
Theorem written cr ps : ByteRelease.fits(length ps) -> ps<>[] -> Forall framed ps -> read (file cr ps)=Some ps.
Proof. intros F NE P;unfold read,file;rewrite (proj2 (ByteRelease.drop_spec _ _ _) eq_refl).
 destruct cr;change (body (field (length ps)++flat_map DispatchIO.packet ps)=Some ps);
 unfold body;rewrite get_field by exact F;
 rewrite (proj2 (ByteRelease.drop_spec _ _ _) eq_refl);
 destruct (Nat.eqb_spec (length ps) 0);try (destruct ps;cbn in *;congruence);
 rewrite count_exact;apply records_written;auto. Qed.
Definition recipient requests xs:=match read xs with Some ps=>DispatchIO.read requests ps|_=>false end.
Theorem recipient_exact rs xs : recipient rs xs=true <->
 exists ps, read xs=Some ps /\ Forall2 DispatchIO.fits (rev (WordPlan.output (DispatchIO.run rs WordPlan.start))) ps.
Proof. unfold recipient,DispatchIO.read;destruct (read xs) eqn:E;rewrite ?DispatchIO.exact_eof;
 split;try discriminate;[intros; eexists;auto|intros [? [[= <-] R]];exact R|intros [? [H _]];discriminate]. Qed.
Print Assumptions accepted.
Print Assumptions written.
Print Assumptions recipient_exact.

(** Run the task stack on the fields of the writer before serializing them.
    This supplies a grammar proof for every emitted proof and classifier. *)
Fixpoint trace ts fs : option (list task) := match fs with []=>Some ts|f::fs=>
 match ts,f with number::ts,Wire.number _=>trace ts fs|t::ts,Wire.tag c=>
 match tags t (N.of_nat c) with Some(q)=>trace (q++ts) fs|_=>None end|_,_=>None end end.
Lemma trace_tag t ts c fs : trace (t::ts) (Wire.tag c::fs)=match tags t (N.of_nat c) with
 | Some q=>trace (q++ts) fs|_=>None end.
Proof. destruct t;reflexivity. Qed.
Definition representable f := match f with Wire.tag _=>True | Wire.number n=>ByteRelease.fits n end.
Lemma traced fs : Forall representable fs -> forall ts rest,
 trace ts fs=Some [] -> spelling [] rest -> spelling ts (ByteRelease.bytes fs rest).
Proof. induction 1 as [|[tag|n] fs R F IH];intros ts rest T S.
 - inversion T;subst;exact S.
 - destruct ts as [|t ts];[discriminate|];rewrite trace_tag in T.
   destruct (tags t (N.of_nat tag)) eqn:E;try discriminate.
   change (spelling (t::ts) ([N.of_nat tag]++ByteRelease.bytes fs rest)).
   eapply more;[apply opcode;exact E|eapply IH;eauto].
 - destruct ts as [|t ts];[discriminate|];destruct t;try discriminate.
   cbn [ByteRelease.bytes];rewrite ByteRelease.num_tail.
   eapply more;[apply digit,R|eapply IH;eauto]. Qed.
Lemma canonical e : ByteRelease.representable e -> framed (DispatchIO.parts e).
Proof. intro F;unfold framed,DispatchIO.parts;cbn [fst snd].
 assert (Z:ByteRelease.fits 0) by reflexivity;assert (U:ByteRelease.fits 1) by reflexivity.
 split.
 - replace (ByteRelease.bytes (DispatchIO.code e) []++[8%N])
   with (ByteRelease.bytes (DispatchIO.code e++[Wire.tag 8]) []) by
    (rewrite DispatchIO.fields_append,DispatchIO.field_suffix;reflexivity).
   eapply traced;[|destruct e as [[n| |a b]|j a b];reflexivity|constructor].
   destruct e as [[n| |a b]|j a b];cbn [ByteRelease.representable] in F;
   decompose [and] F;repeat constructor;assumption.
 - eapply traced;[|destruct e as [[n| |a b]|j a b];reflexivity|constructor].
   destruct e as [[n| |a b]|j a b];cbn [ByteRelease.representable] in F;
   decompose [and] F;repeat constructor;assumption. Qed.
Lemma packets es : flat_map DispatchIO.packet (map DispatchIO.parts es)=ByteRelease.entries es.
Proof. induction es as [|e es IH];[reflexivity|];cbn [map flat_map ByteRelease.entries fold_right] in *;
 rewrite DispatchIO.framed,IH;symmetry;apply ByteRelease.entry_append. Qed.
Theorem frames_emitted rs H : let es:=StockPlan.stream (StockPlan.compile rs H) in
 es<>[] -> ByteRelease.fits (length es)->Forall ByteRelease.representable es ->
 read (DispatchIO.emit rs)=Some (map DispatchIO.parts es).
Proof. intros es N F R;rewrite (DispatchIO.writer rs H);fold es.
 replace (ByteRelease.file false es) with (file false (map DispatchIO.parts es)).
 - apply written;[now rewrite length_map|destruct es;cbn in *;congruence|].
   apply Forall_map,Forall_forall;intros x I;apply canonical;now apply (proj1 (Forall_forall _ _) R).
 - unfold file,ByteRelease.file;now rewrite length_map,packets,ByteRelease.num_tail. Qed.
Definition claim rs xs:=match read xs with Some ps=>if DispatchIO.read rs ps then
 PublicRead.read (flat_map DispatchIO.literal ps) else None|_=>None end.
Theorem claim_at_eof k table rows H xs :
 let rs:=Release.common k table rows in let es:=StockPlan.stream (StockPlan.compile rs H) in
 Forall ByteRelease.representable es -> Forall PublicRead.good rows -> recipient rs xs=true ->
 let pooled:=negb(SymbolicWire.total ConversionWire.D (map Release.raw rows)<=?Release.D table rows) in
 claim rs xs=Some(k,(if pooled then Some table else None),map (PublicRead.row_data pooled) rows).
Proof. intros rs es F G;unfold recipient,claim;destruct (read xs) as [ps|];[|discriminate].
 intro P;rewrite P;apply (DispatchIO.recovers k table rows H ps F G P). Qed.
Print Assumptions frames_emitted.
Print Assumptions claim_at_eof.
