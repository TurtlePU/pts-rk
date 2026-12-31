From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts RadixScan RadixScanPorts RadixPrepare.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

(** The host includes the complete physical alphabets of the sorter and
    scanner. Row fields are the sorter's original [EndKey]/[Digit] chains.
    Transposition builds scanner [Item]/[Branch] roots at plane-list heads. *)
Inductive control : Set :=
| VecNil | Cons | Value | Begin | SkipKey | Select | Build (present:bool)
| JoinLeft | JoinRight | ZipLeft | ZipRight | ZipEnd | Rev | Launch | Walk | Scanned.
Inductive symbol : Set := Sort (s:RadixPorts.symbol) | Scan (s:RadixScanPorts.symbol) | Prep (s:control).
Definition positive s:=match s with Sort x=>RadixPorts.positive x | Scan x=>RadixScanPorts.positive x
 | Prep VecNil|Prep Cons|Prep Value=>true | _=>false end.
Definition aux s:=match s with Sort x=>RadixPorts.aux x | Scan x=>RadixScanPorts.aux x
 |Prep VecNil=>0 |Prep Value|Prep Begin|Prep Select|Prep Launch=>1
 |Prep ZipLeft|Prep Scanned=>3 |Prep ZipRight=>4 |Prep _=>2 end.
Definition znil {A:Set} : term symbol A :=node (Prep VecNil) [].
Definition consv {A:Set} (x xs:term symbol A) :=node (Prep Cons) [x;xs].
Definition ret {A:Set} (x o:term symbol A) :=equation (node (Prep Value) [x]) o.
Definition table (p n:symbol):option(graph symbol nat) :=
  let v:=@var symbol nat in match p,n with
  | Sort x,Sort y=>option_map (place Sort) (RadixPorts.table x y)
  | Scan x,Scan y=>option_map (place Scan) (RadixScanPorts.table x y)
  | Sort RadixPorts.Branch,Prep Begin=>Some(fresh(beside
    (equation(var(Some 0))(node (Prep Begin)[node (Prep JoinLeft)[var None;var(Some 2)]]))
    (equation(var(Some 1))(node (Prep Begin)[var None]))))
  | Sort RadixPorts.Single,Prep Begin=>Some(equation(v 0)(node(Prep SkipKey)[v 1;v 2]))
  | Sort RadixPorts.EndKey,Prep SkipKey=>Some(equation(v 0)(node(Prep Select)[v 1]))
  | Sort (RadixPorts.Digit b),Prep Select=>Some(equation(v 0)(node(Prep(Build b))
       [consv(node(Scan(RadixScanPorts.Item(signal b true)))[]) znil;v 1]))
  | Sort (RadixPorts.Digit x),Prep(Build b)=>Some(equation(v 0)(node(Prep(Build b))
       [consv(node(Scan(RadixScanPorts.Item(signal b x)))[])(v 1);v 2]))
  | Sort RadixPorts.EndKey,Prep(Build _)=>Some(ret (v 0) (v 1))
  | Prep Value,Prep JoinLeft=>Some(equation(v 1)(node(Prep JoinRight)[v 0;v 2]))
  | Prep Value,Prep JoinRight=>Some(equation(v 1)(node(Prep ZipLeft)[v 0;znil;v 2]))
  | Prep Cons,Prep ZipLeft=>Some(equation(v 2)(node(Prep ZipRight)[v 0;v 1;v 3;v 4]))
  | Prep VecNil,Prep ZipLeft=>Some(equation(v 0)(node(Prep ZipEnd)[v 1;v 2]))
  | Prep Cons,Prep ZipRight=>Some(equation(v 3)(node(Prep ZipLeft)
       [v 1;consv(node(Scan(RadixScanPorts.Branch None))[v 2;v 0])(v 4);v 5]))
  | Prep VecNil,Prep ZipEnd=>Some(equation(v 0)(node(Prep Rev)[znil;v 1]))
  | Prep Cons,Prep Rev=>Some(equation(v 1)(node(Prep Rev)[consv(v 0)(v 2);v 3]))
  | Prep VecNil,Prep Rev=>Some(ret (v 0) (v 1))
  | Prep Value,Prep Launch=>Some(equation(v 0)(node(Prep Walk)[znil;v 1]))
  | Prep Cons,Prep Walk=>Some(equation(v 0)(node(Scan(RadixScanPorts.Run Up))[
      node(Scan(RadixScanPorts.StartDown None))[node(Prep Scanned)[v 1;v 2;v 3]]]))
  | Scan (RadixScanPorts.Value _),Prep Scanned=>Some(equation(v 1)(node(Prep Walk)[consv(v 0)(v 2);v 3]))
  | Prep VecNil,Prep Walk=>Some(ret (v 0) (v 1))
  | _,_=>None end.
Definition checked p n := match table p n with None=>true|Some g=>
  positive p && negb(positive n) && conserved (free_names g) (seq 0 (aux p+aux n)) &&
  bound_ok g && graph_arity aux g && (size g<=?4) end.
Lemma all_rules p n : checked p n=true.
Proof.
  destruct p as [p|p|p],n as [n|n|n];destruct p,n;
    repeat match goal with m:mode |- _=>destruct m | x:tag |- _=>destruct x as [[|]|] | b:bool |- _=>destruct b end;reflexivity.
Qed.
Theorem signature : rules_well_formed positive aux table 4.
Proof.
  intros p n rhs T. pose proof (all_rules p n) as H.
  unfold checked in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
  destruct H as [[[[[P N] F] B] A] L]. repeat split;auto using conservation,internal_ok.
Qed.

Definition bitword {A:Set} bs : term symbol A:=rename Sort (RadixPorts.bits bs).
Fixpoint rows {A:Set} (t:rope row) : term symbol A:=match t with
  | Leaf (b,bs)=>node (Sort RadixPorts.Single) [bitword [];bitword (b::bs)]
  | RadixPartition.Fork l r=>node (Sort RadixPorts.Branch) [rows l;rows r] end.
Definition plane {A:Set} (t:RadixScan.bank) : term symbol A:=rename Scan (RadixScanPorts.tree t).
Fixpoint vec {A:Set}(xs:list RadixScan.bank) : term symbol A:=
  match xs with []=>znil | x::tl=>consv (plane x) (vec tl) end.
Definition waiting {A:Set} p (o:term symbol A) :=node (Prep JoinRight) [vec p;o].
Fixpoint draw {A:Set} (t:RadixPrepare.task) (o:term symbol A):graph symbol A:=match t with
  | Visit b=>equation(rows b)(node(Prep Begin)[o])
  | Key b bs=>equation(bitword [])(node(Prep SkipKey)[bitword(b::bs);o])
  | Marker b bs=>equation(bitword(b::bs))(node(Prep Select)[o])
  | Bits b bs a=>equation(bitword bs)(node(Prep(Build b))[vec a;o])
  | ZLeft l r a=>equation(vec l)(node(Prep ZipLeft)[vec r;vec a;o])
  | ZRight x l r a=>equation(vec r)(node(Prep ZipRight)[plane x;vec l;vec a;o])
  | ZEnd r a=>equation(vec r)(node(Prep ZipEnd)[vec a;o])
  | Reverse l a=>equation(vec l)(node(Prep Rev)[vec a;o])
  | RadixPrepare.Returned p=>ret (vec p) o
  | RadixPrepare.Parallel l r=>fresh(beside(draw l (node(Prep JoinLeft)[var None;raise o]))(draw r (var None)))
  | RadixPrepare.Await p r=>draw r (waiting p o)
  end.

Lemma sub_plane {A B:Set}(f:A->term symbol B)t:sub_term f (plane t)=plane t.
Proof. unfold plane;induction t;cbn [plane RadixScanPorts.tree rename sub_term map];rewrite ?IHt1,?IHt2;reflexivity. Qed.
Lemma sub_vec {A B:Set}(f:A->term symbol B)xs:sub_term f (vec xs)=vec xs.
Proof. induction xs;cbn [vec consv sub_term map];rewrite ?sub_plane,?IHxs;reflexivity. Qed.
Lemma sub_bits {A B:Set}(f:A->term symbol B)xs:sub_term f (bitword xs)=bitword xs.
Proof. unfold bitword;induction xs;cbn [bitword RadixPorts.bits rename sub_term map];rewrite ?IHxs;reflexivity. Qed.
Lemma sub_rows {A B:Set}(f:A->term symbol B)t:sub_term f (rows t)=rows t.
Proof. induction t as [[b bs]|l L r R];cbn [rows sub_term map];rewrite ?sub_bits,?L,?R;reflexivity. Qed.
Lemma sub_draw {A B:Set}(f:A->term symbol B)t o:sub_graph f (draw t o)=draw t (sub_term f o).
Proof.
  revert A B f o. induction t;intros A B f o;cbn [draw sub_graph sub_term map ret waiting];
    rewrite ?sub_bits,?sub_rows,?sub_vec,?sub_plane,?IHt1,?IHt2,?IHt;try reflexivity.
  - cbn [sub_term map up];now rewrite raised.
  - cbn [waiting sub_term map];now rewrite sub_vec.
Qed.
Lemma names_plane {A:Set} t:RAMPortGraph.names(@plane A t)=[].
Proof. unfold plane;rewrite free_port;apply RadixScanPorts.names_tree. Qed.
Lemma names_bits {A:Set} xs:RAMPortGraph.names(@bitword A xs)=[].
Proof. unfold bitword;rewrite free_port;apply RadixPorts.names_bits. Qed.
Lemma names_rows {A:Set} t:RAMPortGraph.names(@rows A t)=[].
Proof. induction t as [[b bs]|l L r R];cbn [rows RAMPortGraph.names flat_map];rewrite ?names_bits,?L,?R;reflexivity. Qed.
Lemma names_vec {A:Set} t:RAMPortGraph.names(@vec A t)=[].
Proof. induction t;cbn [vec consv RAMPortGraph.names flat_map];rewrite ?names_plane,?IHt;reflexivity. Qed.
Lemma boundary {A:Set} t (o:term symbol A) : free_names (draw t o)=RAMPortGraph.names o.
Proof.
  revert A o;induction t;intros A o;cbn [draw free_names RAMPortGraph.names flat_map List.app ret waiting];
    rewrite ?IHt,?IHt1,?IHt2,?names_bits,?names_rows,?names_vec,?names_plane,?app_nil_r;try reflexivity.
  - cbn [RAMPortGraph.names flat_map List.app];rewrite app_nil_r,wires_raised.
    change (unbind ((None::map Some (RAMPortGraph.names o))++[None])=RAMPortGraph.names o).
    rewrite unbind_app;cbn [unbind flat_map List.app];change (unbind (map Some (RAMPortGraph.names o))++[]=RAMPortGraph.names o).
    now rewrite slots_raised,app_nil_r.
  - cbn [waiting RAMPortGraph.names flat_map];now rewrite names_vec,app_nil_r.
Qed.
Definition outlet {A:Set}(t:RadixPrepare.task)(o:term symbol A) :=
  match t with RadixPrepare.Returned _=>root_names o | _=>[] end.
Lemma outlet_node {A:Set} t s (xs:list(term symbol A)):outlet t (node s xs)=[].
Proof. destruct t;reflexivity. Qed.
Lemma outlet_wire {A:Set} t:unbind(outlet t (@var symbol (option A) None))=[].
Proof. destruct t;reflexivity. Qed.
Lemma outlet_once {A:Set} t:occurrences(outlet t (@var symbol (option A) None))<=1.
Proof. destruct t;cbn;lia. Qed.
Lemma vec_agent {A:Set} xs:root_names(@vec A xs)=[]. Proof. destruct xs;reflexivity. Qed.
Lemma bits_agent {A:Set} xs:root_names(@bitword A xs)=[]. Proof. destruct xs;reflexivity. Qed.
Lemma rows_agent {A:Set} t:root_names(@rows A t)=[]. Proof. destruct t as [[b bs]|l r];reflexivity. Qed.
Lemma interface {A:Set} t (o:term symbol A):root_wires(draw t o)=outlet t o.
Proof.
  revert A o;induction t;intros A o;cbn [draw root_wires outlet ret root_names];
    rewrite ?vec_agent,?bits_agent,?rows_agent,?IHt,?IHt1,?IHt2,?outlet_node;try reflexivity.
  - apply outlet_wire.
  - apply outlet_node.
Qed.
Lemma visible {A:Set} t (o:term symbol A):exposed(draw t o).
Proof. revert A o;induction t;intros A o;cbn [draw ret exposed];auto.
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
  equivalent (fresh(beside(equation(var None)(waiting p (raise o)))(draw t (var None)))) (draw (RadixPrepare.Await p t) o).
Proof.
  replace (waiting p (raise o)) with (raise (waiting p o)).
  - cbn [draw];apply coupled.
  - unfold raise,waiting;cbn [sub_term map];now rewrite sub_vec.
Qed.
Lemma entered {A:Set} t (o:term symbol A):
  let '(u,k):=RadixPrepare.tick (Visit t) in stage (draw (Visit t) o) k (draw u o).
Proof. destruct t as [[b bs]|l r];apply edge;try reflexivity.
  cbn [draw rows encounter positive table option_map tick sub_graph sub_term map up load nth List.app].
  unfold raise;rewrite !sub_rows;reflexivity.
Qed.
Lemma status t : (exists p,t=RadixPrepare.Returned p) \/ RadixPrepare.busy t.
Proof. destruct t;cbn [RadixPrepare.busy];eauto. Qed.
Theorem maximal_tick t : forall (A:Set)(o:term symbol A),
 (RadixPrepare.busy t \/ exists i,o=var i) ->
 let '(u,w):=RadixPrepare.tick t in stage (draw t o) w (draw u o).
Proof.
  induction t as [b|b bs|b bs|b bs a|l r a|x l r a|r a|xs a|v|l L r R|p r R];intros A o B.
  - apply entered.
  - apply edge;reflexivity.
  - apply edge;reflexivity.
  - destruct bs;apply edge;reflexivity.
  - destruct l;apply edge;reflexivity.
  - destruct r;[apply still|apply edge];reflexivity.
  - destruct r;[apply edge|apply still];reflexivity.
  - destruct xs;apply edge;reflexivity.
  - destruct B as [[]|[i ->]];apply still;reflexivity.
  - specialize (R (option A) (var None) (or_intror (ex_intro _ None eq_refl))).
    destruct (status l) as [[p ->]|Busy].
    + cbn [RadixPrepare.tick];destruct (RadixPrepare.tick r) as [v w];cbn [draw];eapply after.
      * eapply forked with (i:=1) (j:=w);[apply edge;reflexivity|exact R].
      * apply arrive.
    + rewrite RadixPrepare.parallel_busy by exact Busy.
      specialize (L (option A) (node (Prep JoinLeft) [var None;raise o]) (or_introl Busy)).
      destruct (RadixPrepare.tick r),(RadixPrepare.tick l);apply forked;assumption.
  - destruct (status r) as [[q ->]|Busy];[apply edge;reflexivity|].
    rewrite RadixPrepare.await_busy by exact Busy. specialize (R A (waiting p o) (or_introl Busy)).
    destruct (RadixPrepare.tick r);exact R.
Qed.
Lemma trace {A:Set} t d w x (o:term symbol A): RadixPrepare.finishes t d w x ->
  RAMPortTrace.path positive table (draw t o) d w (draw (RadixPrepare.Returned x) o).
Proof.
  induction 1 as [x|t u d w k x Busy T F IH];[constructor|].
  pose proof (@maximal_tick t A o (or_introl Busy)) as S. rewrite T in S.
  destruct S as [g [R E]]. eapply step;[eapply sweep;[constructor|apply visible|exact R|exact E]|exact IH].
Qed.
Theorem transpose {A:Set} t width (o:term symbol A): fixed width t ->
  exists d w, RAMPortTrace.path positive table (equation (rows t) (node (Prep Begin) [o])) d w
    (ret (vec(columns t)) o) /\ d<=(RadixPartition.height t+1)*(3*width+10) /\
    w+(3*width+9)<=RadixPartition.leaves t*(4*width+13).
Proof. intro F;destruct (@transpose_run t width F) as [d [w [R B]]];exists d,w;split;[apply (trace _ R)|exact B]. Qed.
Print Assumptions signature.
Print Assumptions transpose.
