From Stdlib Require Import List PeanoNat Bool Lia.
From PTSrk.MM0Compiler.Explicit Require Mixed ConversionWire SymbolicWire StockPlan WordPlan Release PhysicalRelease.
Import ListNotations.

(** Strip stock tags, ports and citations. Only the exact universe-marker
    shape can supply an MM0 field. A goal port cannot change a proof word. *)
Definition lit (e:ConversionWire.entry) := match e with
| ConversionWire.plain (SymbolicWire.mark n)=>[n] | _=>[] end.
Definition field (r:StockPlan.request) := match r with StockPlan.field n=>[n]|_=>[] end.
Lemma issued s r : flat_map lit (WordPlan.output (WordPlan.advance s r))=
  field r++flat_map lit (WordPlan.output s).
Proof.
  destruct r as [n|sh a b|];cbn [WordPlan.advance WordPlan.push WordPlan.output field flat_map lit];
    try reflexivity. unfold WordPlan.finish;destruct (WordPlan.tags s a),sh;
    cbn [WordPlan.names WordPlan.push WordPlan.ports WordPlan.saved WordPlan.output];try destruct (WordPlan.saved s a); reflexivity.
Qed.
Lemma accumulated s rs : flat_map lit (WordPlan.output (WordPlan.run s rs))=
  rev (flat_map field rs)++flat_map lit (WordPlan.output s).
Proof. revert s;induction rs;intro s;[reflexivity|]. cbn [WordPlan.run flat_map];rewrite IHrs,issued,rev_app_distr,<-app_assoc.
  destruct a;reflexivity. Qed.
Lemma literal_reversal es : flat_map lit (rev es)=rev (flat_map lit es).
Proof. induction es as [|[[k| |i j]|j i k] es H];cbn [rev flat_map lit];rewrite ?flat_map_app,?H;cbn [lit flat_map List.app];rewrite ?app_nil_r;reflexivity. Qed.
Theorem source_fields rs H : flat_map lit (StockPlan.stream (StockPlan.compile rs H))=flat_map field rs.
Proof. rewrite <-WordPlan.emitted,literal_reversal,accumulated,app_nil_r,rev_involutive;reflexivity. Qed.

(** Self-delimiting row packets. Declaration metadata and code use separate
    prefixes. In the pooled mode reading a row yields its kind and program;
    the actual descriptors and unifier are read from the recovered directory. *)
Inductive description := srt (flags:nat) | op (k:nat) (args:list nat) (result:nat) (body:option (list nat))
 | assertion (k:nat) (args schema:list nat) | directory_kind (k:nat).
Definition describe pool r := if pool:bool then directory_kind (PhysicalRelease.kind r) else match r with
| ConversionWire.sort_row f=>srt f | ConversionWire.op_row k ps z u=>op k ps z u
| ConversionWire.assertion k ps u _=>assertion k ps u end.
Definition kind d:=match d with srt _=>4|op k _ _ _|assertion k _ _|directory_kind k=>k end.
Definition fields d := match d with srt f=>[4;f] | directory_kind k=>[k]
| op k args z u=>k::ConversionWire.counted args++z::match u with None=>[0]|Some xs=>1::ConversionWire.counted xs end
| assertion k args u=>k::ConversionWire.counted args++ConversionWire.counted u end.
Fixpoint take n xs : option (list nat*list nat) :=match n,xs with
  | 0,_=>Some ([],xs) | S k,x::tl=>match take k tl with
    | Some (items,rest)=>Some (x::items,rest) | None=>None end | _,_=>None end.
Definition read_list xs:=match xs with n::tl=>take n tl|_=>None end.
Definition read_header pooled xs := match xs with []=>None|k::tl=>
  if pooled:bool then Some (directory_kind k,tl) else
  if k=?4 then match tl with f::rest=>Some (srt f,rest)|_=>None end else
  match read_list tl with None=>None|Some (args,tail)=>
    if (k=?5)||(k=?13) then match tail with
      | z::0::rest=>Some (op k args z None,rest)
      | z::1::rest=>match read_list rest with Some (body,rs)=>Some (op k args z (Some body),rs)|_=>None end
      | _=>None end
    else if (k=?2)||(k=?6)||(k=?14) then match read_list tail with
      | Some (u,rs)=>Some (assertion k args u,rs)|_=>None end else None end end.
Definition well d:=match d with srt _ |directory_kind _=>True |op k _ _ _=>k=5 \/ k=13 |assertion k _ _=>k=2 \/ k=6 \/ k=14 end.
Definition is_proof k := (k=?6)||(k=?14).
Definition read_row pool xs := match read_header pool xs with None=>None|Some (d,tl)=>
  if is_proof (kind d) then match read_list tl with Some (p,rest)=>Some ((d,p),rest)|_=>None end
  else Some ((d,[]),tl) end.
Definition row_fields (x:description*list nat) :=fields (fst x)++if is_proof (kind (fst x)) then ConversionWire.counted (snd x) else [].
Lemma list_exact xs tail : read_list (ConversionWire.counted xs++tail)=Some (xs,tail).
Proof. change (take (length xs) (xs++tail)=Some (xs,tail));induction xs as [|x xs IH];cbn;rewrite ?IH;reflexivity. Qed.
Lemma header_exact pool r tl : well (describe false r) ->
  read_header pool (fields (describe pool r)++tl)=Some (describe pool r,tl).
Proof.
  destruct pool;[reflexivity|]. destruct r as [f|k ps z [u|]|k ps us body];
    cbn [well describe];intro W;repeat destruct W as [->|W];try subst k;try destruct W;
    cbn [describe fields List.app read_header Nat.eqb orb];rewrite <-?app_assoc,?list_exact;try reflexivity. all: cbn [List.app];now rewrite list_exact.
Qed.
Lemma row_exact pool r p tl : well (describe false r) -> (is_proof (PhysicalRelease.kind r)=false -> p=[]) ->
  read_row pool (row_fields (describe pool r,p)++tl)=Some ((describe pool r,p),tl).
Proof.
  intros W P. unfold read_row,row_fields;cbn [fst snd];rewrite <-app_assoc,header_exact by exact W.
  assert (K:kind (describe pool r)=PhysicalRelease.kind r) by (destruct pool,r;reflexivity).
  rewrite K;destruct (is_proof _) eqn:T;[rewrite list_exact;reflexivity|rewrite (P eq_refl);reflexivity].
Qed.
Definition row_data pool r :=(describe pool (Release.raw r), match Release.meaning r with
  | Release.prove _ _ p=>map (fun c=>Release.word (fst c)) (Release.commands p) | _=>[] end).
Lemma numeric xs :flat_map field (map StockPlan.field xs)=xs.
Proof. induction xs as [|x xs IH];cbn;rewrite ?IH;reflexivity. Qed.
Lemma no_gate rep e :flat_map field (Release.compare_event rep e)=[].
Proof. assert (L:forall xs,flat_map field (map Release.exact xs)=[]) by (induction xs;cbn;auto).
  destruct e;unfold Release.compare_event;auto. Qed.
Lemma proof_fields c p : flat_map field (Release.body_requests c p)=map (fun c=>Release.word (fst c)) (Release.commands p).
Proof.
  unfold Release.body_requests; cbn [flat_map field List.app];rewrite !flat_map_app;cbn [flat_map field List.app].
  induction (Release.commands p) as [|[cmd e] cs IH];cbn [map flat_map fst snd field List.app];[reflexivity|].
  rewrite flat_map_app,no_gate;cbn [List.app];now rewrite IH.
Qed.
Lemma row_observable pool r : Release.shape r -> well (describe false (Release.raw r)) ->
  flat_map field (Release.requests pool r)=row_fields (row_data pool r).
Proof.
  intros Sh K;unfold Release.requests,Release.markers;rewrite flat_map_app,numeric.
  unfold row_data,row_fields;cbn [fst snd]. unfold Release.shape in Sh.
  destruct (Release.meaning r) as [|name c|name c p];rewrite ?proof_fields;destruct (Release.raw r) as [f|k ps z u|k ps us [[xs g]|]];try contradiction.
  - destruct pool;reflexivity.
  - cbn [well describe] in K;destruct K as [->| ->];destruct pool,u;cbn [ConversionWire.counted describe fields kind PhysicalRelease.kind is_proof Nat.eqb orb ConversionWire.fields List.app flat_map];rewrite ?app_nil_r;reflexivity.
  - subst k; destruct pool;cbn [describe fields kind PhysicalRelease.kind is_proof Nat.eqb orb ConversionWire.fields List.app flat_map];rewrite ?app_nil_r;reflexivity.
  - destruct Sh as [-> E]. apply (f_equal (@length nat)) in E;rewrite !length_map in E.
    destruct name,pool;cbn [describe fields kind PhysicalRelease.kind is_proof Nat.eqb orb ConversionWire.fields ConversionWire.counted List.app];
      rewrite <-?app_assoc;cbn [List.app];unfold ConversionWire.counted;rewrite length_map, <-E, <-?app_assoc;cbn [List.app];reflexivity.
Qed.

Fixpoint read_rows pool fuel xs :=match xs with []=>Some []|_::_=>
  match fuel with 0=>None | S n=>match read_row pool xs with None=>None|Some (d,rest)=>
    option_map (cons d) (read_rows pool n rest) end end end.
Definition read xs := match xs with
| 75::k::rest=>option_map (fun ds=>(k,@None (list nat),ds)) (read_rows false (length rest) rest)
| 76::k::tail=>match read_list tail with None=>None |Some (table,rest)=>
  option_map (fun ds=>(k,Some table,ds)) (read_rows true (length rest) rest) end
| _=>None end.
Definition good r:= Release.shape r /\ well (describe false (Release.raw r)).
Lemma no_program pool r : good r -> is_proof (PhysicalRelease.kind (Release.raw r))=false -> snd (row_data pool r)=[].
Proof. unfold good,Release.shape,row_data;destruct (Release.meaning r) as [| |name c p];auto.
  destruct (Release.raw r) as [| |k ds u [[xs g]|]];intros [H _];try contradiction;destruct H as [-> E];destruct name;discriminate. Qed.
Lemma row_nonempty pool r : fields (describe pool (Release.raw r))<>[].
Proof. destruct pool,(Release.raw r);discriminate. Qed.
Lemma read_all pool rs : Forall good rs -> forall fuel,length rs<=fuel ->
  read_rows pool fuel (flat_map (fun r=>row_fields (row_data pool r)) rs)=Some (map (row_data pool) rs).
Proof.
  induction 1;intros fuel bound;[destruct fuel;reflexivity|]. destruct fuel;[cbn in bound;lia|].
  cbn [flat_map map];remember (flat_map _ l) as tail.
  assert (E:read_row pool (row_fields (row_data pool x)++tail)=Some (row_data pool x,tail)).
  { unfold row_data at 1 2. apply row_exact;[apply H|now apply (no_program pool)]. }
  assert (N:row_fields (row_data pool x)++tail<>[]) by (unfold row_fields,row_data;intro N;
    apply app_eq_nil in N as [N _];apply app_eq_nil in N as [N _];apply (row_nonempty pool x);exact N).
  destruct (row_fields (row_data pool x)++tail);[contradiction|]. cbn [read_rows];rewrite E;subst tail;rewrite IHForall;[reflexivity|cbn in bound;lia].
Qed.
Lemma numeric_rows pool rs : Forall good rs -> flat_map field (flat_map (Release.requests pool) rs)=flat_map (fun r=>row_fields (row_data pool r)) rs.
Proof. induction 1;[reflexivity|]. cbn [flat_map];destruct H as [S W];now rewrite flat_map_app,IHForall,(row_observable pool x S W). Qed.
Lemma rows_fit pool rs : length rs<=length (flat_map (fun r=>row_fields (row_data pool r)) rs).
Proof. induction rs;cbn [flat_map length];[lia|]. rewrite length_app.
  assert (P:0<length (row_fields (row_data pool a))) by (unfold row_fields,row_data;cbn [fst];rewrite length_app;
    pose proof (row_nonempty pool a);destruct (fields (describe pool (Release.raw a)));[contradiction|cbn;lia]);lia.
Qed.
Theorem recover k table rs H : Forall good rs ->
  let pool:=negb (SymbolicWire.total ConversionWire.D (map Release.raw rs)<=?Release.D table rs) in
  read (flat_map lit (StockPlan.stream (StockPlan.compile (Release.common k table rs) H)))=
    Some (k,(if pool then Some table else None),map (row_data pool) rs).
Proof.
  intro G;rewrite source_fields;unfold Release.common;cbn zeta.
  destruct (negb _) eqn:P;rewrite flat_map_app,numeric,numeric_rows by exact G.
  - pose proof (list_exact table (flat_map (fun r=>row_fields (row_data true r)) rs)) as T.
    cbn [ConversionWire.counted List.app] in T;cbn [List.app read];rewrite T,read_all;auto using rows_fit.
  - cbn [List.app read];rewrite read_all;auto using rows_fit.
Qed.
Print Assumptions source_fields.
Print Assumptions recover.
