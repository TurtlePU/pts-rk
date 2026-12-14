From Stdlib Require Import List PeanoNat Lia.
From PTSrk.MM0Compiler.Explicit Require Wire GroundCallWire SymbolicWire.
Import ListNotations.

Inductive entry := plain (l:SymbolicWire.line) | cite (previous left right:nat).
Definition marker n:=plain (SymbolicWire.mark n).
Definition fresh:=plain SymbolicWire.fresh.
Definition port a b:=plain (SymbolicWire.port a b).
Definition classifier e:=match e with plain l=>SymbolicWire.classifier l | cite _ a b=>SymbolicWire.classifier (SymbolicWire.port a b) end.
Definition write e:=match e with plain l=>SymbolicWire.write l | cite j a b=>GroundCallWire.record (GroundCallWire.global j) (classifier e) end.
Definition annotations e := match e with
| plain (SymbolicWire.port a _) => GroundCallWire.global a++GroundCallWire.global a++classifier e
| plain SymbolicWire.fresh=>GroundCallWire.sort 0++GroundCallWire.sort 0++classifier e
| _=>classifier e end.
Definition cast_tag f := match f with Wire.tag 6=>true | _=>false end.
Lemma no_paths e : filter cast_tag (write e)=[].
Proof. destruct e as [[i| |a b]|j a b]; reflexivity. Qed.
Theorem total_paths es : filter cast_tag (flat_map write es)=[].
Proof. induction es; cbn; auto. now rewrite filter_app,no_paths,IHes. Qed.

Record gate := Gate { new_left:bool; new_right:bool; left_id:nat; right_id:nat; earlier:option nat }.
Definition output g := (if new_left g then [fresh] else [])++
  (if new_right g then [fresh] else [])++
  [match earlier g with Some j=>cite j (left_id g) (right_id g) | None=>port (left_id g) (right_id g) end].
Inductive action := silent | proof_ref | theorem_call (premises:list gate) (out:gate)
  | hypothesis (out:gate) | convert (out:gate).
Definition effect a := match a with
  | proof_ref=>(0,true) | theorem_call ps _=>(length ps,true)
  | convert _=>(1,true) | _=>(0,false) end.
Definition checks a := match a with theorem_call ps g=>ps++[g] | hypothesis g | convert g=>[g] | _=>[] end.
Definition instruction := (nat*action)%type.
Definition program (ps:list instruction) (last:gate) :=
  map (fun p=>marker (fst p)) ps ++ flat_map output (flat_map (fun p=>checks (snd p)) ps++[last]).
Inductive row := sort_row (flags:nat) | op_row (kind:nat) (params:list nat) (result:nat) (body:option (list nat))
| assertion (kind:nat) (params schema:list nat) (proof:option (list instruction*gate)).
Definition counted (xs:list nat) := length xs::xs.
Definition fields r := match r with
| sort_row f=>[4;f]
| op_row k ps s body=>k::counted ps++s::match body with None=>[0] | Some u=>1::counted u end
| assertion k ps u p=>k::counted ps++counted u++match p with None=>[] | Some (prog,_)=>[length prog] end end.
Definition D r := match r with
| sort_row _=>1 | op_row _ ps _ u=>1+length ps+match u with None=>0 | Some xs=>length xs end
| assertion _ ps u _=>1+length ps+length u end.
Definition P r := match r with assertion _ _ _ (Some (xs,_))=>length xs | _=>0 end.
Definition valid r := match r with assertion _ _ _ (Some (xs,_))=>
  GroundCallWire.stack_run 0 (map (fun p=>effect (snd p)) xs) 1 | _=>True end.
Definition body r := match r with assertion _ _ _ (Some (xs,g))=>program xs g | _=>[] end.
Definition rows r:=map marker (fields r)++body r.
Definition file k rs := map marker [75;k]++flat_map rows rs.
Definition payload es := Wire.number (length es)::flat_map write es.
Lemma field_count r : length (fields r)<=5*D r.
Proof.
  destruct r as [f|k ps s [u|]|k ps u [[xs g]|]]; cbn [fields D counted];
    repeat first [rewrite length_app | progress cbn [length counted List.app]]; lia.
Qed.

Section Bytes.
Variable w:nat->nat.
Hypotheses (width:forall i,w i<=16) (zero:w 0=1) (one:w 1=1).
Local Abbreviation sz := (Wire.size w).
Definition bytes es:=sz (flat_map write es).
Lemma bytes_app a b : bytes (a++b)=bytes a+bytes b.
Proof. unfold bytes; now rewrite flat_map_app,Wire.size_app. Qed.
Lemma bytes_cons e es : bytes (e::es)=sz (write e)+bytes es.
Proof. unfold bytes; cbn [flat_map]; apply Wire.size_app. Qed.
Theorem largest_statement e : sz (classifier e)<=35.
Proof. destruct e; apply SymbolicWire.longest_statement; auto. Qed.
Lemma citation_size j a b : sz (write (cite j a b))<=53.
Proof. unfold write,GroundCallWire.record; rewrite Wire.size_app. cbn [GroundCallWire.global GroundCallWire.leaf Wire.size fold_right].
  pose proof (largest_statement (cite j a b)); specialize (width j); lia. Qed.
Theorem literal_annotations e : sz (annotations e)<=sz (write e).
Proof. destruct e as [[i| |a b]|j a b]; unfold write,annotations,classifier,SymbolicWire.write,SymbolicWire.classifier,
  GroundCallWire.record,GroundCallWire.identity,GroundCallWire.lam,GroundCallWire.form,GroundCallWire.pi,GroundCallWire.sort,GroundCallWire.local,GroundCallWire.global,GroundCallWire.leaf;
  cbn [List.app Wire.size fold_right]; lia. Qed.
Lemma ann_bytes xs : sz (flat_map annotations xs)<=bytes xs.
Proof. induction xs; [reflexivity|]. cbn [flat_map]; rewrite Wire.size_app,bytes_cons.
  pose proof (literal_annotations a); lia. Qed.
Lemma gate_size g : bytes (output g)<=89.
Proof.
  destruct g as [a b i j old]; unfold output.
  cbn [new_left new_right left_id right_id earlier].
  destruct a,b,old as [n|]; cbn [List.app]; repeat rewrite bytes_cons;
    change (bytes []) with 0; cbn [fresh port write];
    pose proof (SymbolicWire.fresh_size w zero one); pose proof (SymbolicWire.port_size w width zero one i j);
    try pose proof (citation_size n i j); cbn [write] in *; lia.
Qed.
Lemma mapped {X} (f:X->list entry) xs k : (forall x,bytes (f x)<=k) ->
  bytes (flat_map f xs)<=k*length xs.
Proof. intro H; induction xs; [cbn;lia|]. cbn [flat_map length]; rewrite bytes_app; specialize (H a); nia. Qed.
Lemma markers {X} (f:X->nat) xs : bytes (map (fun x=>marker (f x)) xs)<=20*length xs.
Proof. induction xs; [reflexivity|]. cbn [map length]; rewrite bytes_cons.
  pose proof (SymbolicWire.mark_size w width zero one (f a)); cbn [marker write]; lia. Qed.
Lemma gates_bound ps : length (flat_map (fun p:instruction=>checks (snd p)) ps)<=
  length ps+fold_right (fun k n=>fst k+n) 0 (map (fun p=>effect (snd p)) ps).
Proof. induction ps as [|[tok a] ps IH]; [reflexivity|]. cbn [flat_map map fold_right snd length].
  rewrite length_app. destruct a; cbn [checks effect fst length]; rewrite ?length_app; cbn [length]; lia. Qed.
Theorem proof_bytes ps g : GroundCallWire.stack_run 0 (map (fun p=>effect (snd p)) ps) 1 ->
  bytes (program ps g)<=198*length ps.
Proof. intro H; pose proof (GroundCallWire.operand_budget _ _ _ H) as K. rewrite length_map in K.
  unfold program; rewrite bytes_app. pose proof (markers (@fst nat action) ps).
  pose proof (mapped output (flat_map (fun p=>checks (snd p)) ps++[g]) 89 gate_size) as C.
  rewrite length_app in C; cbn [length] in C. pose proof (gates_bound ps). unfold instruction in *; lia. Qed.
Theorem declaration_bytes r : bytes (map marker (fields r))<=100*D r.
Proof. pose proof (markers (fun x:nat=>x) (fields r)); pose proof (field_count r); change (bytes (map marker (fields r))<=20*length (fields r)) in H; lia. Qed.
Lemma row_bound r : valid r -> bytes (rows r)<=100*D r+198*P r.
Proof.
  intro H; unfold rows; rewrite bytes_app. apply Nat.add_le_mono; [apply declaration_bytes|].
  destruct r as [f|k ps s u|k ps u [[xs g]|]]; cbn [valid P body] in *; try reflexivity.
  now apply proof_bytes.
Qed.
Theorem physical_budget k rs : Forall valid rs ->
  36+sz (payload (file k rs))<=92+100*SymbolicWire.total D rs+198*SymbolicWire.total P rs.
Proof.
  intro H. assert (B:bytes (flat_map rows rs)<=100*SymbolicWire.total D rs+198*SymbolicWire.total P rs).
  { induction H; [reflexivity|]. cbn [flat_map SymbolicWire.total]; rewrite bytes_app. pose proof (row_bound _ H); lia. }
  assert (F:bytes (file k rs)<=40+100*SymbolicWire.total D rs+198*SymbolicWire.total P rs).
  { unfold file; rewrite bytes_app. apply Nat.le_trans with (40+bytes (flat_map rows rs)); [apply Nat.add_le_mono_r|lia].
    exact (markers (fun i:nat=>i) [75;k]). }
  unfold payload; cbn [Wire.size fold_right]; fold (bytes (file k rs)).
  pose proof (width (length (file k rs))); lia.
Qed.
Theorem annotation_budget k rs : Forall valid rs ->
  sz (flat_map annotations (file k rs))<=92+100*SymbolicWire.total D rs+198*SymbolicWire.total P rs.
Proof.
  intro H. pose proof (physical_budget k rs H) as K; unfold payload in K; cbn [Wire.size fold_right] in K.
  pose proof (ann_bytes (file k rs)); unfold bytes in *; lia.
Qed.
(** A number marker has a constant classifier and no inline annotation. Only
    the lambda of a first-use port carries an inline annotation. This sharper
    bound is independent even of the declaration layout in the input file. *)
Definition inline e:=match e with plain (SymbolicWire.port a _)=>GroundCallWire.global a | _=>[] end.
Lemma inline_bytes es : sz (flat_map inline es)<=bytes es.
Proof. induction es as [|e es IH]; [reflexivity|]. cbn [flat_map]; rewrite Wire.size_app,bytes_cons.
  apply Nat.add_le_mono; [|exact IH]. destruct e as [[i| |a b]|j a b]; try apply Nat.le_0_l.
  unfold inline,write,SymbolicWire.write,GroundCallWire.record,GroundCallWire.identity,
    GroundCallWire.lam,GroundCallWire.global,GroundCallWire.leaf.
  cbn [List.app Wire.size fold_right]; lia.
Qed.
Lemma no_inline xs : flat_map inline (map marker xs)=[].
Proof. induction xs; cbn [map flat_map inline marker List.app]; auto. Qed.
Theorem proof_annotations k rs : Forall valid rs ->
  sz (flat_map inline (file k rs))<=198*SymbolicWire.total P rs.
Proof.
  intro H. unfold file. rewrite flat_map_app,no_inline; cbn [List.app].
  induction H; [reflexivity|]. cbn [flat_map SymbolicWire.total]. rewrite flat_map_app,Wire.size_app.
  assert (B:sz (flat_map inline (rows x))<=198*P x).
  { unfold rows; rewrite flat_map_app,no_inline; cbn [List.app].
    eapply Nat.le_trans; [apply inline_bytes|].
    destruct x as [f|k' ps z u|k' ps u [[xs g]|]]; cbn [valid P body] in *; try reflexivity.
    now apply proof_bytes. }
  lia.
Qed.
End Bytes.
Print Assumptions proof_annotations.
Print Assumptions physical_budget.
Print Assumptions largest_statement.
Print Assumptions annotation_budget.
Print Assumptions total_paths.

(** The optional pin contains one canonical postorder record per reached body
    node. Each retained constructor edge is a child slot of a physical prefix
    instruction. The input also pays for one root index per opaque definition. *)
Fixpoint pin_nodes us := match us with []=>0 | u::r=>3+SymbolicWire.children u+pin_nodes r end.
Lemma pin_nodes_count slots us : SymbolicWire.forest slots us -> slots+pin_nodes us=4*length us.
Proof. induction 1; cbn [pin_nodes length]; lia. Qed.
Lemma pin_body us : SymbolicWire.forest 1 us -> pin_nodes us<=4*length us.
Proof. intro F; pose proof (pin_nodes_count _ _ F); lia. Qed.
Theorem pin_declaration args us : SymbolicWire.forest 1 us ->
  16*(1+5+args+pin_nodes us)<=96*(1+args+length us).
Proof. intro F; pose proof (pin_body us F); lia. Qed.
Print Assumptions pin_declaration.

(** Charged separately when the public interface leaves definition bodies
    opaque. Each root is a different retained public operation. *)
Record pinned := Pin { arity:nat; code:list SymbolicWire.ucmd }.
Definition pin_fields p:=5+arity p+pin_nodes (code p).
Definition pin_units p:=1+arity p+length (code p).
Theorem interpretation_budget roots ops :
  roots<=length ops -> Forall (fun p=>code p=[] \/ SymbolicWire.forest 1 (code p)) ops ->
  33+16*(2+roots+SymbolicWire.total pin_fields ops)<=65+96*SymbolicWire.total pin_units ops.
Proof.
  intros R H. assert (B:16*(length ops+SymbolicWire.total pin_fields ops)<=96*SymbolicWire.total pin_units ops).
  { clear R. induction H; [reflexivity|]. cbn [length SymbolicWire.total]. unfold pin_fields,pin_units in *.
    destruct H as [E|F]; [rewrite E; cbn [pin_nodes length]; lia|pose proof (pin_body _ F); lia]. }
  lia.
Qed.
Print Assumptions interpretation_budget.

(** Independent wire template for the measured family. The proof words are
    read from the stripped source, and the gate schedule follows the source
    seed, consume and merge laws independently of the JavaScript gate planner. *)
Definition doubling_schema d := match d with
  | 0=>[50] | S k=>176::repeat 177 k++[50;50]++map (fun i=>50+64*i) (rev (seq 1 k)) end.
Definition fixture d r words :=
  let decl:=map marker ( [75;3;4;0;4;6]++
    flat_map fields [op_row 5 [] 1 None;op_row 5 [0] 1 None;op_row 5 [1;1] 1 None;
      op_row 5 [384;257] 1 None;op_row 5 [1] 1 (Some (doubling_schema d));
      assertion 2 [1] [50;54;48] None;assertion 2 [1] [48;54;50] None;
      assertion 2 [] [49;54;50;54;50] None]++[6;0;3;49;54;50;length words]++words) in
  let g:=length decl in let x:=g+3 in let y:=g+5 in let adapter:=g+6 in
  let gg:=port g g in let xx:=port x x in let yy:=port y y in
  payload (decl++[fresh;gg;gg;fresh;xx;fresh;yy;yy;gg]++
    flat_map (fun _=>[gg;xx;cite adapter y y;yy;gg;gg;gg;gg]) (seq 1 (r-1))++[gg]).
