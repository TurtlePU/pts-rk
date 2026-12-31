From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

(** The two presence flags are part of the finite return symbol. Its
    auxiliaries are exactly the roots that exist, zero bucket first. *)
Inductive symbol : Set :=
| EmptyTree | Single | Branch | EndKey | Digit (b : bool)
| PairOut (z o : bool)
| Split | Pop | JoinLeft | JoinRight (z o : bool) | Continue | Iterate.

Definition positive s :=
  match s with EmptyTree | Single | Branch | EndKey | Digit _ | PairOut _ _ => true
  | _ => false end.
Definition width (b:bool) := if b then 1 else 0.
Definition aux s :=
  match s with
  | EmptyTree | EndKey => 0 | Digit _ | Split => 1
  | Single | Branch | Pop | JoinLeft | Continue | Iterate => 2
  | PairOut z o => width z + width o | JoinRight z o => width z + width o + 1
  end.
Definition has {X} (x : option X) := if x then true else false.
Definition fields {X} (x : option X) : list X := match x with Some a => [a] | None => [] end.
Definition at_slot {A:Set} (b:bool) (i:nat) (f:nat->term symbol A) := if b then Some (f i) else None.
Definition slots {A:Set} z o i (f:nat->term symbol A) :=
  (at_slot z i f, at_slot o (i+width z) f).
Definition joined {X} (fork:X->X->X) (x y:option X) :=
  match x,y with Some a, Some b => Some(fork a b) | Some _, None=>x | None,_=>y end.
Definition fork_term {A:Set} (x y:term symbol A) := node Branch [x;y].
Definition plus {A:Set} := @joined (term symbol A) fork_term.
Definition packet {A:Set} (z o:option(term symbol A)) :=
  node (PairOut (has z) (has o)) (fields z ++ fields o).
Definition pending {A:Set} (z o:option(term symbol A)) (output:term symbol A) :=
  node (JoinRight (has z) (has o)) (fields z ++ fields o ++ [output]).
Definition route {A:Set} (bit:bool) (tail data:term symbol A) :=
  let v:=node Single [tail;data] in if bit then packet None (Some v) else packet (Some v) None.
Definition get_tree {A:Set} (x:option(term symbol A)) := match x with None => node EmptyTree [] | Some t=>t end.

Definition table (p n:symbol) : option(graph symbol nat) :=
  let v:=@var symbol nat in
  match p,n with
  | EmptyTree,Split => Some (equation (packet None None) (v 0))
  | Single,Split => Some (equation (v 0) (node Pop [v 1;v 2]))
  | Branch,Split => Some (fresh (beside
      (equation (var (Some 0)) (node Split [node JoinLeft [var None;var (Some 2)]]))
      (equation (var (Some 1)) (node Split [var None]))))
  | EndKey,Pop => Some (equation (route false (node EndKey []) (v 0)) (v 1))
  | Digit b,Pop => Some (equation (route b (v 0) (v 1)) (v 2))
  | PairOut z o,JoinLeft =>
      let '(x,y):=slots z o 0 v in let i:=width z+width o in
      Some (equation (v i) (pending x y (v (S i))))
  | PairOut rz ro,JoinRight lz lo =>
      let i:=width rz+width ro in
      let '(x,y):=slots lz lo i v in let '(u,w):=slots rz ro 0 v in
      Some (equation (packet (plus x u) (plus y w)) (v (i+width lz+width lo)))
  | PairOut z o,Continue =>
      let '(x,y):=slots z o 0 v in let i:=width z+width o in
      Some (equation (v i) (node Iterate [get_tree (plus x y);v (S i)]))
  | EndKey,Iterate => Some (equation (v 0) (v 1))
  | Digit false,Iterate => Some (equation (v 1) (node Split [node Continue [v 0;v 2]]))
  | _,_ => None end.

Definition checked p n :=
  match table p n with None=>true | Some g=>
    positive p && negb(positive n) &&
    conserved (free_names g) (seq 0 (aux p+aux n)) &&
    bound_ok g && graph_arity aux g && (size g<=?3)
  end.
Lemma all_rules p n : checked p n=true.
Proof. destruct p,n; repeat match goal with b:bool |- _ => destruct b end; reflexivity. Qed.
Theorem signature : rules_well_formed positive aux table 3.
Proof.
  intros p n rhs T. pose proof (all_rules p n) as H.
  unfold checked in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
  destruct H as [[[[[P N] F] B] A] L]. repeat split;auto using conservation,internal_ok.
Qed.

(** A payload is a binary word. Its constructor chain stays attached to its
    unique record wire throughout every rule. *)
Fixpoint bits {A:Set} (bs:list bool) : term symbol A :=
  match bs with []=>node EndKey [] | b::tl=>node (Digit b) [bits tl] end.
Fixpoint counter {A:Set} (n:nat) : term symbol A :=
  match n with 0=>node EndKey [] | S k=>node (Digit false) [counter k] end.
Definition bytes := list bool.
Fixpoint tree {A:Set} (t:rope(cursor bytes)) : term symbol A :=
  match t with Leaf (k,x)=>node Single [bits k;bits x]
  | Fork l r=>fork_term (tree l) (tree r) end.
Definition root {A:Set} (b:bank bytes) := option_map (@tree A) b.
Definition bucket {A:Set} b := @get_tree A (root b).
Definition reply {A:Set} (p:chunk bytes) := @packet A (root (fst p)) (root (snd p)).
Definition waiting {A:Set} (p:chunk bytes) (o:term symbol A) := pending (root(fst p)) (root(snd p)) o.
Fixpoint draw {A:Set} (t:task bytes) (o:term symbol A) : graph symbol A :=
  match t with
  | Start b=>equation (bucket b) (node Split [o])
  | Read k x=>equation (bits k) (node Pop [bits x;o])
  | Returned p=>equation (reply p) o
  | Parallel l r=>fresh (beside (draw l (node JoinLeft [var None;raise o])) (draw r (var None)))
  | Await p r=>draw r (waiting p o)
  end.
Definition diagram {A:Set} (m:machine bytes) (o:term symbol A) :=
  match m with
  | Loop n t=>equation (counter n) (node Iterate [bucket t;o])
  | Finish n t=>draw t (node Continue [counter n;o])
  | Answer t=>equation (bucket t) o end.

Lemma sub_bits {A B:Set} (f:A->term symbol B) x : sub_term f (bits x)=bits x.
Proof. induction x;cbn;congruence. Qed.
Lemma sub_tree {A B:Set} (f:A->term symbol B) t : sub_term f (tree t)=tree t.
Proof. induction t as [[k x]|l L r R];cbn;rewrite ?sub_bits,?L,?R;reflexivity. Qed.
Lemma sub_bucket {A B:Set}(f:A->term symbol B)b:sub_term f (bucket b)=bucket b.
Proof. destruct b;[apply sub_tree|reflexivity]. Qed.
Lemma sub_reply {A B:Set}(f:A->term symbol B)p:sub_term f (reply p)=reply p.
Proof. destruct p as [[z|] [o|]];cbn [reply packet root has fields fst snd option_map List.app sub_term map];rewrite ?sub_tree;reflexivity. Qed.
Lemma sub_waiting {A B:Set}(f:A->term symbol B)p o:sub_term f (waiting p o)=waiting p (sub_term f o).
Proof. destruct p as [[z|] [w|]];cbn [waiting pending root has fields fst snd option_map List.app sub_term map];rewrite ?sub_tree;reflexivity. Qed.
Lemma sub_draw {A B:Set}(f:A->term symbol B)t o:
  sub_graph f (draw t o)=draw t (sub_term f o).
Proof.
  revert A B f o. induction t;intros A B f o;cbn [draw sub_graph sub_term map];
    rewrite ?sub_bits,?sub_bucket,?sub_reply,?IHt1,?IHt2,?IHt,?sub_waiting;try reflexivity.
  cbn [sub_term map up];now rewrite raised.
Qed.

Lemma names_bits {A:Set} x : RAMPortGraph.names (@bits A x)=[].
Proof. induction x;cbn;rewrite ?app_nil_r;assumption || reflexivity. Qed.
Lemma names_tree {A:Set} t : RAMPortGraph.names (@tree A t)=[].
Proof. induction t as [[k x]|l L r R];cbn;rewrite ?names_bits,?L,?R;reflexivity. Qed.
Lemma names_bucket {A:Set} b : RAMPortGraph.names (@bucket A b)=[].
Proof. destruct b;[apply names_tree|reflexivity]. Qed.
Lemma names_reply {A:Set} p : RAMPortGraph.names (@reply A p)=[].
Proof. destruct p as [[z|] [o|]];cbn [reply packet root has fields fst snd option_map List.app RAMPortGraph.names flat_map];rewrite ?names_tree;reflexivity. Qed.
Lemma names_waiting {A:Set} p (o:term symbol A) : RAMPortGraph.names (waiting p o)=RAMPortGraph.names o.
Proof. destruct p as [[z|] [w|]];cbn [waiting pending root has fields fst snd option_map List.app RAMPortGraph.names flat_map];rewrite ?names_tree,?app_nil_r;reflexivity. Qed.
Lemma boundary {A:Set} t (o:term symbol A) : free_names (draw t o)=RAMPortGraph.names o.
Proof.
  revert A o;induction t;intros A o;cbn [draw free_names RAMPortGraph.names flat_map List.app];
    rewrite ?IHt,?IHt1,?IHt2,?names_bits,?names_bucket,?names_reply,?names_waiting,?app_nil_r;try reflexivity.
  cbn [RAMPortGraph.names flat_map List.app];rewrite app_nil_r,wires_raised.
  change (unbind ((None::map Some (RAMPortGraph.names o))++[None])=RAMPortGraph.names o).
  rewrite unbind_app;cbn [unbind flat_map List.app];change (unbind (map Some (RAMPortGraph.names o))++[]=RAMPortGraph.names o).
  now rewrite slots_raised,app_nil_r.
Qed.

Definition outlet {A:Set} (t:task bytes)(o:term symbol A) :=
  match t with Returned _=>root_names o | _=>[] end.
Lemma outlet_node {A:Set} t s (xs:list(term symbol A)):outlet t (node s xs)=[].
Proof. destruct t;reflexivity. Qed.
Lemma outlet_wait {A:Set} t p (o:term symbol A):outlet t (waiting p o)=[].
Proof. apply outlet_node. Qed.
Lemma outlet_wire {A:Set} t:unbind(outlet t (@var symbol (option A) None))=[].
Proof. destruct t;reflexivity. Qed.
Lemma outlet_once {A:Set} t:occurrences(outlet t (@var symbol (option A) None))<=1.
Proof. destruct t;cbn;lia. Qed.
Lemma bucket_agent {A:Set} b : root_names (@bucket A b)=[].
Proof. destruct b as [t|];[destruct t as [[k x]|]|];reflexivity. Qed.
Lemma bits_agent {A:Set} k : root_names (@bits A k)=[].
Proof. destruct k;reflexivity. Qed.
Lemma interface {A:Set} t (o:term symbol A) : root_wires (draw t o)=outlet t o.
Proof.
  revert A o;induction t;intros A o;cbn [draw root_wires outlet root_names];
    rewrite ?bucket_agent,?bits_agent,?IHt,?IHt1,?IHt2,?outlet_node,?outlet_wait;try reflexivity.
  apply outlet_wire.
Qed.
Lemma visible {A:Set} t (o:term symbol A) : exposed(draw t o).
Proof.
  revert A o;induction t;intros A o;cbn [draw exposed];auto.
  split;[split;auto|];cbn [root_wires];rewrite !interface,outlet_node;apply outlet_once.
Qed.

Definition stage {A:Set}(g:graph symbol A) w h :=
  exists j,scan positive table g w j /\ equivalent j h.
Lemma edge {A:Set}(x y:term symbol A) h :
  encounter positive table x y=Some h -> stage (equation x y) 1 h.
Proof. intro H;exists h;split;[apply interact,H|constructor]. Qed.
Lemma still {A:Set}(x y:term symbol A) :
  encounter positive table x y=None -> stage (equation x y) 0 (equation x y).
Proof. intro H;eexists;split;[apply skip,H|constructor]. Qed.
Lemma after {A:Set}(x y z:graph symbol A) w:stage x w y -> equivalent y z -> stage x w z.
Proof. intros [g [M E]] F;exists g;split;[exact M|eapply across;eassumption]. Qed.
Lemma forked {A:Set}(g h p q:graph symbol (option A)) i j :
  stage g i p -> stage h j q -> stage (fresh(beside g h)) (i+j) (fresh(beside p q)).
Proof. intros [x [X Q]][y [Y R]];exists(fresh(beside x y));split;
  [apply inside,independent;assumption|apply under_wire,components;assumption]. Qed.
Lemma coupled {A:Set} t (v:term symbol A):
  equivalent (fresh(beside(equation(var None)(raise v))(draw t (var None)))) (draw t v).
Proof. eapply across;[apply forward;rewrite boundary;reflexivity|];rewrite sub_draw;constructor. Qed.
Lemma arrive {A:Set} p t (o:term symbol A) :
  equivalent (fresh(beside(equation(var None)(waiting p (raise o)))(draw t (var None)))) (draw (Await p t) o).
Proof.
  replace (waiting p (raise o)) with (raise (waiting p o)) by apply sub_waiting.
  cbn [draw];apply coupled.
Qed.

Lemma entered {A:Set} t (o:term symbol A) :
  let '(t',w):=tick (Start t) in stage (draw (Start t) o) w (draw t' o).
Proof.
  destruct t as [t|];[destruct t as [[k x]|l r]|];apply edge;try reflexivity.
  cbn [draw bucket get_tree root tree option_map fork_term encounter positive table
    sub_graph sub_term map up load nth List.app].
  unfold raise. rewrite !sub_tree. reflexivity.
Qed.
Lemma popped {A:Set} k x (o:term symbol A) :
  stage (draw (Read k x) o) 1 (draw (Returned (route_leaf k x)) o).
Proof. destruct k as [|[|] tl];apply edge;reflexivity. Qed.
Lemma received_left {A:Set} p (r o:term symbol A):
  stage (draw (Returned p) (node JoinLeft [r;o])) 1 (equation r (waiting p o)).
Proof. destruct p as [[z|] [w|]];apply edge;reflexivity. Qed.
Lemma received_right {A:Set} p q (o:term symbol A):
  stage (draw (Returned q) (waiting p o)) 1 (draw (Returned (cat p q)) o).
Proof. destruct p as [[z|] [w|]],q as [[u|] [v|]];apply edge;reflexivity. Qed.
Lemma packed {A:Set} p n (o:term symbol A):
  stage (diagram (Finish n (Returned p)) o) 1 (diagram (Loop n (pack p)) o).
Proof. destruct p as [[z|] [w|]];apply edge;reflexivity. Qed.
Lemma status (t:task bytes) : (exists p,t=Returned p) \/ busy t.
Proof. destruct t;cbn [busy];eauto. Qed.
Theorem maximal_tick t : forall (A:Set)(o:term symbol A),
  (busy t \/ exists i,o=var i) ->
  let '(u,w):=tick t in stage (draw t o) w (draw u o).
Proof.
  induction t as [b|k x|p|l L r R|p r R];intros A o B.
  - apply entered.
  - apply popped.
  - destruct B as [[]|[i ->]]. apply still;reflexivity.
  - specialize (R (option A) (var None) (or_intror (ex_intro _ None eq_refl))).
    destruct (status l) as [[p ->]|Busy].
    + cbn [tick];destruct (tick r) as [v w]. cbn [draw]. eapply after.
      * eapply forked with (i:=1) (j:=w);[apply received_left|exact R].
      * apply arrive.
    + rewrite parallel_busy by exact Busy.
      specialize (L (option A) (node JoinLeft [var None;raise o]) (or_introl Busy)).
      destruct (tick r),(tick l);apply forked;assumption.
  - destruct (status r) as [[q ->]|Busy];[apply received_right|].
    rewrite await_busy by exact Busy. specialize (R A (waiting p o) (or_introl Busy)).
    destruct (tick r);exact R.
Qed.

Theorem maximal_round {A:Set} m (i:A) :
  RAMPortGraph.round positive table (diagram m (var i)) (snd(pulse m)) (diagram (fst(pulse m)) (var i)).
Proof.
  assert (M:let '(u,w):=pulse m in stage (diagram m (var i)) w (diagram u (var i))).
  { destruct m as [[|n] b|n t|b];try (apply edge;reflexivity).
    - destruct (status t) as [[p ->]|Busy];[apply packed|].
      rewrite finish_busy by exact Busy.
      pose proof(@maximal_tick t A (node Continue [counter n;var i]) (or_introl Busy)) as T.
      destruct (tick t);exact T.
    - apply still. destruct b as [t|];[destruct t as [[k x]|]|];reflexivity. }
  destruct (pulse m) as [u w]. destruct M as [g [Scan E]].
  eapply sweep;[constructor|destruct m;cbn [diagram exposed];auto using visible|exact Scan|exact E].
Qed.
Theorem transport {A:Set} m n d w (i:A) :
  RadixInteraction.path m d w n ->
  RAMPortTrace.path positive table (diagram m (var i)) d w (diagram n (var i)).
Proof.
  induction 1 as [m|m u d w k v T _ IH];[constructor|].
  pose proof (maximal_round m i) as M. rewrite T in M.
  eapply RAMPortTrace.step;[exact M|exact IH].
Qed.
Print Assumptions signature.
Print Assumptions transport.
