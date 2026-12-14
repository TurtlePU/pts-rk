From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk.MM0Compiler.Explicit Require Wire GroundCallWire.
Import ListNotations Wire.
Local Open Scope list_scope.

Inductive line := mark (i:nat) | fresh | port (a b:nat).
Definition classifier x := match x with
  | mark _ => GroundCallWire.sort 0 | fresh => GroundCallWire.sort 1
  | port a b => GroundCallWire.pi (GroundCallWire.global a) (GroundCallWire.global b) end.
Definition write x := GroundCallWire.record (match x with
  | mark n => GroundCallWire.sort n
  | fresh => GroundCallWire.form (GroundCallWire.sort 0) (GroundCallWire.sort 0)
  | port a _ => GroundCallWire.identity a end) (classifier x).
Definition payload xs := number (length xs)::flat_map write xs.

Section Budget.
Variable w:nat->nat.
Hypothesis width : forall n, w n<=16.
Hypothesis zero : w 0=1.
Hypothesis one : w 1=1.
Local Abbreviation sz := (Wire.size w).
Definition bytes xs := sz (flat_map write xs).
Lemma bytes_app a b : bytes (a++b)=bytes a+bytes b.
Proof. unfold bytes. rewrite flat_map_app, Wire.size_app. reflexivity. Qed.
Lemma bytes_cons a b : bytes (a::b)=sz (write a)+bytes b.
Proof. unfold bytes; cbn [flat_map]; apply Wire.size_app. Qed.
Ltac literal := unfold write,classifier, GroundCallWire.identity,GroundCallWire.lam,
  GroundCallWire.record,GroundCallWire.form,GroundCallWire.pi,GroundCallWire.global,
  GroundCallWire.local,GroundCallWire.sort,GroundCallWire.leaf;
  cbn [List.app Wire.size fold_right]; rewrite ?zero,?one.
Lemma mark_size i : sz (write (mark i))<=20.
Proof. literal; specialize (width i); lia. Qed.
Lemma fresh_size : sz (write fresh)=8.
Proof. literal; reflexivity. Qed.
Lemma port_size a b : sz (write (port a b))<=73.
Proof. literal; pose proof (width a); pose proof (width b); lia. Qed.
Theorem longest_statement x : sz (classifier x)<=35.
Proof. destruct x; literal; try lia. pose proof (width a); pose proof (width b); lia. Qed.
Lemma marks_size xs : bytes (map mark xs)<=20*length xs.
Proof. induction xs; [reflexivity|]. cbn [map length]. rewrite bytes_cons. pose proof (mark_size a); lia. Qed.

(** One retained construction outputs its head, the child REFERENCES and
    one fresh type. Reusing an existing expression emits nothing. *)
Definition application h xs := mark (S h)::map mark xs++[fresh].
Lemma app_size h xs : bytes (application h xs)<=28+20*length xs.
Proof. unfold application. rewrite bytes_cons, bytes_app, bytes_cons, fresh_size.
  change (bytes []) with 0.
  pose proof (mark_size (S h)); pose proof (marks_size xs); lia. Qed.
Definition retain (keep:bool) (x:list line) := if keep then x else [].
Lemma retained b xs : bytes (retain b xs)<=bytes xs.
Proof. destruct b; cbn [retain]; [lia|apply Nat.le_0_l]. Qed.

(** MMB unification is prefix notation. A constructor consumes one pending
    slot and creates one per child. A URef consumes one, including URefs
    to saved constructors. Distinct formal leaves are paid by descriptors. *)
Inductive ucmd := uref | uterm (keep:bool) (head:nat) (args:list nat).
Definition children u := match u with uref=>0 | uterm _ _ xs=>length xs end.
Definition uemit u := match u with uref=>[] | uterm k h xs=>retain k (application h xs) end.
Inductive forest : nat -> list ucmd -> Prop :=
| uend : forest 0 []
| unext slots u us : forest (slots+children u) us -> forest (S slots) (u::us).
Lemma prefix_edges s us : forest s us ->
  s+fold_right (fun u n=>children u+n) 0 us=length us.
Proof. induction 1; cbn; lia. Qed.
Lemma ubytes us : bytes (flat_map uemit us)<=
  28*length us+20*fold_right (fun u n=>children u+n) 0 us.
Proof. induction us as [|u us IH]; [reflexivity|]. cbn [flat_map length fold_right].
  rewrite bytes_app. destruct u; cbn [uemit children]; [change (bytes []) with 0; lia|].
  pose proof (retained keep (application head args)); pose proof (app_size head args); lia. Qed.
Theorem unification_budget s us : forest s us -> bytes (flat_map uemit us)<=48*length us.
Proof. intros H. pose proof (prefix_edges _ _ H); pose proof (ubytes us); lia. Qed.

(** A physical proof instruction. Thm and ThmSave both take the explicit
    claimed result plus all actuals and premises off the native stack. *)
Definition edge := (nat*(nat*nat))%type.
Inductive pcmd :=
| term_ (keep:bool) (op:nat) (args:list nat)
| ref_ | save_ | hyp_ (keep:bool) (slot:nat)
| thm_ (keep:bool) (callee:nat) (actuals:list nat) (ps:list edge) (result a b:nat).
Definition effect p := match p with
  | term_ _ _ xs=>(length xs,true) | ref_=>(0,true) | save_=>(1,true)
  | hyp_ _ _=>(1,false) | thm_ _ _ xs ps _ _ _=>(S (length xs+length ps),true) end.
Definition link (p:edge) := port (fst (snd p)) (snd (snd p)).
Definition pemit p := match p with
  | term_ k h xs=>retain k (application h xs) | ref_ | save_ => []
  | hyp_ k i=>retain k [mark 0;mark i]
  | thm_ k c xs ps result a b=>retain k
    (mark (S c)::map mark xs++map (fun p=>mark (fst p)) ps++[mark result]++map link ps++[port a b]) end.
Lemma mapped_bound {X} (f:X->line) xs k :
  (forall x, sz (write (f x))<=k) -> bytes (map f xs)<=k*length xs.
Proof. intros H; induction xs; [cbn [length]; rewrite Nat.mul_0_r; reflexivity|].
  cbn [length map]; rewrite bytes_cons. specialize (H a); nia. Qed.
Lemma pcost p : bytes (pemit p)<=113*(1+fst (effect p)).
Proof.
  destruct p as [k h xs| | |k i|k c xs ps result a b]; cbn [effect fst pemit].
  all: try solve [cbv [bytes flat_map Wire.size fold_right]; lia].
  all: eapply Nat.le_trans; [apply retained|].
  - pose proof (app_size h xs); lia.
  - rewrite !bytes_cons; pose proof (mark_size 0); pose proof (mark_size i).
    change (bytes []) with 0; lia.
  - rewrite bytes_cons,!bytes_app. cbn [List.app]; rewrite !bytes_cons.
    pose proof (marks_size xs); pose proof (mark_size (S c)); pose proof (mark_size result).
    pose proof (port_size a b).
    pose proof (mapped_bound (fun p:edge=>mark (fst p)) ps 20 (fun p=>mark_size (fst p))).
    pose proof (mapped_bound link ps 73 (fun p=>port_size (fst (snd p)) (snd (snd p)))).
    change (bytes []) with 0. unfold edge in *. lia.
Qed.
Lemma pcosts ps : bytes (flat_map pemit ps)<=
  113*(length ps+fold_right (fun p n=>fst p+n) 0 (map effect ps)).
Proof. induction ps; [reflexivity|]. cbn [map length fold_right flat_map].
  rewrite bytes_app; pose proof (pcost a); lia. Qed.
Theorem proof_budget ps out : GroundCallWire.stack_run 0 (map effect ps) out ->
  bytes (flat_map pemit ps)<=226*length ps.
Proof. intro H. pose proof (GroundCallWire.operand_budget _ _ _ H).
  rewrite length_map in H0. pose proof (pcosts ps); lia. Qed.

(** The fixed per-row portion includes both counts, hypothesis references,
    formal descriptors and any distinct parameter leaves, the root and the
    final port. Each formal has an eight-byte MMB descriptor, every hypothesis
    its own UHyp, and every row a physical top-level declaration record. *)
Definition formal p := [mark 0;mark p;fresh].
Definition framing kind params selected nodes hyps goal (steps:option nat) a b :=
  [mark kind; mark (length params)]++map mark params++[mark nodes]++
  flat_map formal selected++[mark (length hyps)]++map mark hyps++[mark goal]++
  (match steps with Some n=>[mark n;port a b] | None=>[] end).
Lemma formal_bytes ps : bytes (flat_map formal ps)<=48*length ps.
Proof. induction ps; [reflexivity|]. cbn [flat_map length]. rewrite bytes_app.
  unfold formal; rewrite !bytes_cons,fresh_size. change (bytes []) with 0.
  pose proof (mark_size 0); pose proof (mark_size a); fold formal in *. lia. Qed.
Lemma row_framing kind params selected nodes hyps goal steps a b : length selected<=length params ->
  bytes (framing kind params selected nodes hyps goal steps a b)<=
  193+68*length params+20*length hyps.
Proof.
  intro H. unfold framing. rewrite !bytes_app. cbn [List.app].
  pose proof (formal_bytes selected); pose proof (marks_size params); pose proof (marks_size hyps).
  destruct steps as [s|]; repeat rewrite bytes_cons; change (bytes []) with 0;
  repeat match goal with |- context [sz (write (mark ?i))] =>
     first [match goal with H: sz (write (mark i))<=20 |- _ => fail 2 end |
     pose proof (mark_size i)] end; pose proof (port_size a b); lia.
Qed.
End Budget.
Print Assumptions longest_statement.
Print Assumptions unification_budget.
Print Assumptions proof_budget.
Print Assumptions row_framing.

(** Fields may be interleaved by the writer. Attribution partitions the
    entries without changing their size. The input units are physical sort,
    operator and parameter descriptors, declaration records, UHyps, prefix
    instructions and proof instructions, irrespective of heap sharing. *)
From Stdlib Require Import Sorting.Permutation.
Record row := Row { kind:nat; params:list nat; leaves:list nat; nodes:nat;
  hyps:list nat; goal:nat; steps:option nat; source_tag:nat; target_tag:nat;
  unifier:list ucmd; proof:list pcmd }.
Definition decl r := framing (kind r) (params r) (leaves r) (nodes r)
  (hyps r) (goal r) (steps r) (source_tag r) (target_tag r) ++ flat_map uemit (unifier r).
Definition decl_words r := 1+length (params r)+length (hyps r)+length (unifier r).
Definition proof_words r := length (proof r).
Definition valid_row r := length (leaves r)<=length (params r) /\
  forest (S (length (hyps r))) (unifier r) /\
  exists out, GroundCallWire.stack_run 0 (map effect (proof r)) out.
Fixpoint total {X} (f:X->nat) xs := match xs with []=>0 | x::rest=>f x+total f rest end.
Definition proofs r := flat_map pemit (proof r).
Theorem certificate_bytes w (W:forall n,w n<=16) (Z:w 0=1) (O:w 1=1) sig rs xs :
  Forall valid_row rs ->
  Permutation xs (map mark sig ++ flat_map decl rs ++ flat_map proofs rs) ->
  36 + Wire.size w (payload xs) <=
    52 + 20*length sig +193*total decl_words rs +226*total proof_words rs.
Proof.
  intros V P.
  assert (Perm:forall a b, Permutation a b -> bytes w a=bytes w b). {
    intros a b H; induction H; [reflexivity|now rewrite !bytes_cons,IHPermutation|
      rewrite !bytes_cons; lia|congruence]. }
  assert (B: bytes w (flat_map decl rs)<=193*total decl_words rs /\
             bytes w (flat_map proofs rs)<=226*total proof_words rs). {
    clear P. induction V as [|r rs [L [F [out St]]] _ [I J]]; [now split|].
    cbn [flat_map total]; rewrite !bytes_app.
    assert (D:bytes w (decl r)<=193*decl_words r). {
      unfold decl,decl_words. rewrite bytes_app.
      pose proof (row_framing w W Z O (kind r) (params r) (leaves r) (nodes r)
        (hyps r) (goal r) (steps r) (source_tag r) (target_tag r) L).
      pose proof (unification_budget w W Z O _ _ F); lia. }
    assert (Q:bytes w (proofs r)<=226*proof_words r) by exact (proof_budget w W Z O _ _ St).
    lia. }
  unfold payload; cbn [Wire.size fold_right]. fold (bytes w xs).
  rewrite (Perm _ _ P), !bytes_app. pose proof (marks_size w W Z O sig).
  specialize (W (length xs)); lia.
Qed.
Print Assumptions certificate_bytes.

Definition signature_fields wanted flags (ops:list (nat*list nat)) :=
  [73;wanted;length flags]++flags++[length ops]++
    flat_map (fun o=>fst o::length (snd o)::snd o) ops.
Lemma signature_budget wanted flags ops : length (signature_fields wanted flags ops)<=
  4+length flags+2*total (fun o=>1+length (snd o)) ops.
Proof.
  assert (B:length (flat_map (fun o:nat*list nat=>fst o::length (snd o)::snd o) ops)
               <=2*total (fun o=>1+length (snd o)) ops). {
    induction ops as [|[s args] rest IH]; [reflexivity|].
    cbn [flat_map total fst snd]. rewrite length_app; cbn [length]; lia. }
  unfold signature_fields. rewrite !length_app. cbn [length]; lia.
Qed.
Theorem physical_budget w (W:forall n,w n<=16) (Z:w 0=1) (O:w 1=1) wanted flags ops rs xs :
  Forall valid_row rs ->
  Permutation xs (map mark (signature_fields wanted flags ops)++flat_map decl rs++flat_map proofs rs) ->
  36+Wire.size w (payload xs)<=132+
    193*(length flags+total (fun o=>1+length (snd o)) ops+total decl_words rs)+226*total proof_words rs.
Proof. intros V P. pose proof (certificate_bytes _ W Z O _ _ _ V P).
  pose proof (signature_budget wanted flags ops); lia. Qed.
Print Assumptions physical_budget.

(** Independent full-file oracle. The source schema is fixed, the number
    of physical doubling operations in each of two actuals is arbitrary. *)
Definition dag_node := list nat.
Fixpoint node_rows base (ds:list dag_node) : list line * list nat := match ds with
  | []=>([],[])
  | d::rest=>let id:=base+length d in
    let '(tail_,slots):=node_rows (S id) rest in (map mark d++fresh::tail_,id::slots) end.
Inductive proof_node := hyp (i:nat) | call (callee:nat) (args ps:list nat) (out:nat).
Fixpoint body_rows tags hs prev (ps:list proof_node) : list line := match ps with
  | []=>let b:=nth (length prev-1) prev 0 in [port (nth b tags 0) (nth b tags 0)]
  | hyp i::rest=>mark 0::mark i::body_rows tags hs (prev++[nth i hs 0]) rest
  | call c xs inputs out::rest=>
    let id:=fun i=>nth i tags 0 in let same:=fun i=>port (id i) (id i) in
    mark (S c)::map mark xs++map mark inputs++[mark out]++
    map (fun p=>same (nth p prev 0)) inputs++[same out]++body_rows tags hs (prev++[out]) rest end.
Definition append_row prefix kind params ds hs goal ps :=
  let pre:=prefix++map mark (kind::length params::params++[length ds]) in
  let '(items,tags):=node_rows (length pre) ds in
  pre++items++map mark (length hs::hs++[goal])++
  match ps with []=>[] | _=>mark (length ps)::body_rows tags hs [] ps end.
Definition doubled base k := map (fun i=>[1;base+i;base+i]) (seq 0 k).
Definition doubling k :=
  let sig:=map mark (signature_fields 3 [2;6] [(0,[0;0]);(1,[0]);(1,[0]);(1,[1;1])]) in
  let unary prefix kind ps:=append_row prefix kind [0] [[0;0];[2;0];[3;0]] [1] 2 ps in
  let axioms:=unary (unary sig 2 []) 2 [] in
  let merge:=append_row axioms 2 [0;0] [[0;0];[3;0];[0;1];[3;2];[4;1;3]] [1;3] 4 [] in
  let hidden:=unary merge 14 [hyp 0;call 1 [0] [0] 2] in
  let a:=k in let base:=k+2 in let b:=base+k in let qa:=b+2 in let qb:=S qa in let goal:=S qb in
  let ds:=[[0;0]]++doubled 0 k++[[2;a];[0;1]]++doubled base k++[[2;b];[3;a];[3;b];[4;qa;qb]] in
  payload (append_row hidden 6 [0;0] ds [S a;S b] goal
    [hyp 0;call 3 [a] [0] qa;hyp 1;call 3 [b] [2] qb;call 2 [a;b] [1;3] goal]).
