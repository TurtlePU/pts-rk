From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortExposure.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts RadixScan RadixScanPorts
   RadixPrepare RadixPreparePorts RadixWork RadixOrder RadixWordScan.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Abbreviation host := RadixPreparePorts.symbol.
Local Abbreviation pos := RadixPreparePorts.positive.
Local Abbreviation rules := RadixPreparePorts.table.
Definition box {A:Set}(g:graph host (option A))(o:term host A) :=
  fresh (beside (equation(var None)(raise o)) g).

Lemma box_open {A:Set}(g:graph host (option A))(o:term host A):
  exposed g -> root_wires g=[] -> exposed (box g o).
Proof.
  intros E V. split;[split;[exact I|exact E]|]. cbn [root_wires root_names];rewrite V,app_nil_r,roots_raised.
  cbn [List.app occurrences filter length];change (S(occurrences(map Some(root_names o)))<=1).
  rewrite none_raised;lia.
Qed.
Lemma box_step {A:Set} (g h:graph host (option A)) w (o:term host A):
  exposed g -> root_wires g=[] -> (exists v,scan pos rules g w v /\equivalent v h) ->
  round pos rules (box g o) w (box h o).
Proof.
  intros E V [v [M Q]]. eapply sweep;[constructor|apply box_open;assumption| |].
  - apply inside;apply independent with(i:=0)(j:=w);[apply skip;reflexivity|exact M].
  - apply under_wire,components;[constructor|exact Q].
Qed.
Lemma adjust {A:Set}(g h:graph host A) d w : RAMPortTrace.path pos rules g d w h ->
  d<>0 -> forall g' h',equivalent g' g -> equivalent h h' -> RAMPortTrace.path pos rules g' d w h'.
Proof.
  induction 1 as [g|g mid k d w h R P IH];[lia|];intros _ g' h' B E.
  destruct d as [|d].
  - inversion P;subst;econstructor;[eapply reroute;[exact B|exact R|exact E]|constructor].
  - econstructor;[eapply reroute;[exact B|exact R|constructor]|apply IH;[lia|constructor|exact E]].
Qed.

Definition scan_box {A:Set} t (o:term host A) :=
  box (place Scan (RadixScanPorts.draw t (var None))) o.
Lemma scan_trace {A:Set} t d w x (o:term host A) : RadixScan.finishes t d w x ->
  RAMPortTrace.path pos rules (scan_box t o) d w (scan_box (RadixScan.Returned x) o).
Proof.
  induction 1 as [x|t u d w k x B T _ IH];[constructor|].
  pose proof (@RadixScanPorts.maximal_tick t (option A) (var None) (or_introl B)) as M.
  rewrite T in M;destruct M as [g [M E]]. eapply step;[|exact IH]. apply box_step.
  - apply RAMPortInjection.visible,RadixScanPorts.visible.
  - rewrite visible_roots,RadixScanPorts.interface. destruct t;try reflexivity;contradiction.
  - exists (place Scan g);split;[|apply equivalence,E].
    eapply (available Scan RadixScanPorts.positive pos RadixScanPorts.table rules);[intros;reflexivity|intros p n;destruct p,n;reflexivity|exact M].
Qed.
Lemma raised_plane {A:Set} x:raise (@RadixPreparePorts.plane A x)=RadixPreparePorts.plane x.
Proof. apply RadixPreparePorts.sub_plane. Qed.
Lemma scan_start {A:Set} m t (o:term host A):equivalent (scan_box (RadixScan.Visit m t) o)
  (equation(RadixPreparePorts.plane t)(node(Scan(RadixScanPorts.Run m))[o])).
Proof.
  unfold scan_box,box. eapply across;[apply forward;rewrite RAMPortInjection.boundary,RadixScanPorts.boundary;reflexivity|].
  cbn [RadixScanPorts.draw place rename sub_graph sub_term map lower].
  change (equivalent (equation (sub_term(lower o)(RadixPreparePorts.plane t))(node(Scan(RadixScanPorts.Run m))[o])) (equation(RadixPreparePorts.plane t)(node(Scan(RadixScanPorts.Run m))[o]))).
  rewrite RadixPreparePorts.sub_plane;constructor.
Qed.
Lemma scan_end {A:Set} (x:RadixScan.result)(o:term host A):equivalent (scan_box (RadixScan.Returned x) o)
  (equation(node(Scan(RadixScanPorts.Value(fst x)))[RadixPreparePorts.plane(snd x)])o).
Proof.
  unfold scan_box,box. eapply across;[apply forward;rewrite RAMPortInjection.boundary,RadixScanPorts.boundary;reflexivity|].
  cbn [RadixScanPorts.draw RadixScanPorts.reply place rename sub_graph sub_term map lower].
  change (equivalent (equation (node(Scan(RadixScanPorts.Value(fst x)))[sub_term(lower o)(RadixPreparePorts.plane(snd x))])o) (equation(node(Scan(RadixScanPorts.Value(fst x)))[RadixPreparePorts.plane(snd x)])o)).
  rewrite RadixPreparePorts.sub_plane;constructor.
Qed.
Definition running {A:Set} mode t (o:term host A) :=
  equation (RadixPreparePorts.plane t)(node(Scan(RadixScanPorts.Run mode))[o]).
Definition completed {A:Set} (x:RadixScan.result)(o:term host A) :=
  equation(node(Scan(RadixScanPorts.Value(fst x)))[RadixPreparePorts.plane(snd x)])o.
Lemma traverse_ports {A:Set} m t (o:term host A):exists d w,
  RAMPortTrace.path pos rules (running m t o) d w (completed (traverse m t) o) /\
  d<=3*RadixScan.height t+1 /\ w+3=4*RadixScan.leaves t.
Proof.
  destruct (traverse_run t m) as [d [w [T C]]]. exists d,w;split;[|exact C].
  eapply adjust;[apply scan_trace,T|inversion T;lia|apply back,scan_start|apply scan_end].
Qed.
Definition plane_answer t:=traverse (Down None) (snd(traverse Up t)).
Lemma plane_ports {A:Set} t (o:term host A):exists d w,
  RAMPortTrace.path pos rules (running Up t (node(Scan(RadixScanPorts.StartDown None))[o])) d w
    (completed (plane_answer t) o) /\ d<=6*RadixScan.height t+3 /\ w+5=8*RadixScan.leaves t.
Proof.
  destruct (traverse_ports Up t (node(Scan(RadixScanPorts.StartDown None))[o])) as [d [v [L [D V]]]].
  destruct (traverse_ports (Down None) (snd(traverse Up t)) o) as [e [u [R [E U]]]].
  exists (d+(1+e)),(v+(1+u));split.
  - eapply link;[exact L|];eapply step;[apply firing;reflexivity|exact R].
  - destruct (shape t Up) as [H K]. rewrite H in U;rewrite K in E;lia.
Qed.
Definition walk {A:Set} xs acc (o:term host A):=
  equation (vec xs)(node(Prep Walk)[vec acc;o]).
Definition answers xs:=map (fun t=>snd(plane_answer t)) xs.
Lemma walk_ports {A:Set} xs K H (o:term host A):
  Forall(fun t=>RadixScan.leaves t=K /\ RadixScan.height t=H) xs ->
  forall acc,exists d w,RAMPortTrace.path pos rules (walk xs acc o) d w
      (ret (vec(rev(answers xs)++acc)) o) /\
    d<=1+length xs*(6*H+5) /\ w<=1+length xs*(8*K).
Proof.
  induction 1 as [|x xs [L Hx] _ IH];intro acc.
  - exists 1,1;split;[apply one,firing;reflexivity|cbn;lia].
  - destruct (plane_ports x (node(Prep Scanned)[vec xs;vec acc;o])) as [d [v [Run [D V]]]].
    specialize (IH (snd(plane_answer x)::acc)) as [e [u [Rest [E U]]]].
    exists (1+(d+(1+e))),(1+(v+(1+u)));split.
    + eapply step;[apply firing;reflexivity|]. eapply link;[exact Run|].
      unfold answers;cbn [map rev];rewrite <-app_assoc;cbn [List.app].
      eapply step;[apply firing;reflexivity|exact Rest].
    + cbn [length Nat.mul];nia.
Qed.

Definition as_word (x:row) : word := if fst x then Some (snd x) else None.
Fixpoint plane_of j (t:rope row):RadixScan.bank :=match t with
  | Leaf x=>Lane(bit_at j (as_word x))
  | RadixPartition.Fork l r=>RadixScan.Fork None (plane_of j l) (plane_of j r) end.
Lemma plane_of_shape j t : RadixScan.leaves(plane_of j t)=RadixPartition.leaves t /\
  RadixScan.height(plane_of j t)=RadixPartition.height t.
Proof. induction t;[split;reflexivity|];destruct IHt1,IHt2;cbn;split;congruence. Qed.
Lemma zip_app l r : length l=length r -> forall xs ys,zip(l++xs)(r++ys)=zip l r++zip xs ys.
Proof. revert r;induction l;intros [] N xs ys;try discriminate;cbn;[reflexivity|f_equal;apply IHl;cbn in N;lia]. Qed.
Lemma zip_rev l r : length l=length r -> rev(zip l r)=zip (rev l)(rev r).
Proof. revert r;induction l;intros [] N;try discriminate;cbn;[reflexivity|].
  rewrite zip_app by (rewrite !length_rev;cbn in N;lia). rewrite IHl by (cbn in N;lia);reflexivity.
Qed.
Lemma zip_maps {A} (f g:A->RadixScan.bank) is:
  zip (map f is) (map g is)=map(fun j=>RadixScan.Fork None (f j)(g j))is.
Proof. induction is;cbn;congruence. Qed.
Lemma from_indices {A} (xs:list A) d : map (fun i=>nth i xs d) (seq 0 (length xs))=xs.
Proof. induction xs;[reflexivity|];cbn [length seq map nth];rewrite <-seq_shift,map_map;f_equal;exact IHxs. Qed.
Lemma columns_spec t : forall w,fixed w t -> rev(columns t)=map (fun j=>plane_of j t) (seq 0 (S w)).
Proof.
  induction t as [[b bs]|l L r R];intros w W.
  - inversion W as [|? ? Width _];cbn [snd] in Width;subst w.
    cbn [columns];rewrite rev_involutive;cbn [seq map length];unfold signals;cbn [map].
    rewrite <-seq_shift,map_map.
    destruct b;cbn [as_word fst snd bit_at option_map signal plane_of];f_equal.
    all:rewrite <- (from_indices bs false) at 1;rewrite map_map;apply map_ext;reflexivity.
  - apply Forall_app in W as [Wl Wr]. cbn [columns].
    rewrite zip_rev by (rewrite (@columns_length l w Wl),(@columns_length r w Wr);reflexivity).
    rewrite (L w Wl),(R w Wr),zip_maps;reflexivity.
Qed.
Lemma plane_of_values j t : RadixScan.seq_of (plane_of j t) =
  map (bit_at j) (map as_word (RadixPartition.seq_of t)).
Proof. induction t;cbn;rewrite ?map_app,?IHt1,?IHt2;reflexivity. Qed.
Lemma readback j t : RadixScan.seq_of (snd(plane_answer (plane_of j t))) =
  map (bit_at j) (scan_words None (map as_word (RadixPartition.seq_of t))).
Proof. unfold plane_answer;rewrite scan_contents,plane_of_values;exact (map_scan j (map as_word (RadixPartition.seq_of t)) None). Qed.

Definition result_planes w t:=map (fun j=>snd(plane_answer (plane_of j t))) (seq 0 (S w)).
Definition row_start {A:Set} t (o:term host A) :=equation(rows t)(node(Prep Begin)[node(Prep Launch)[o]]).
Theorem verified_row_scan {A:Set} t width (o:term host A): fixed width t ->
  exists d w, RAMPortTrace.path pos rules (row_start t o) d w (ret (vec(result_planes width t)) o) /\
    d<=(RadixPartition.height t+1)*(3*width+10)+2+(width+1)*(6*RadixPartition.height t+5) /\
    w<=RadixPartition.leaves t*(12*width+21)+2 /\
    forall j,j<=width -> RadixScan.seq_of(snd(plane_answer(plane_of j t)))=
      map(bit_at j)(scan_words None(map as_word(RadixPartition.seq_of t))).
Proof.
  intro W;destruct (@transpose A t width (node(Prep Launch)[o]) W) as [d [v [Go [D V]]]].
  pose proof (@columns_spec t width W) as Spec.
  assert (Shape:Forall (fun x=>RadixScan.leaves x=RadixPartition.leaves t /\
                               RadixScan.height x=RadixPartition.height t) (columns t)).
  { rewrite <- (rev_involutive(columns t)),Spec;apply Forall_rev;apply Forall_forall;intros x M.
    apply in_map_iff in M as [j [<- _]];apply plane_of_shape. }
  destruct (walk_ports o Shape []) as [e [u [Rest [E U]]]]. rewrite app_nil_r in Rest.
  unfold answers in Rest;rewrite <-map_rev,Spec,map_map in Rest.
  pose proof (@columns_length t width W) as Len. rewrite Len in E,U.
  exists (d+(1+e)),(v+(1+u));split.
  - eapply link;[exact Go|];eapply step;[apply firing;reflexivity|exact Rest].
  - repeat split;intros;try apply readback;nia.
Qed.
Print Assumptions verified_row_scan.

Definition sort_box {A:Set} m (o:term host A) :=
  box (place Sort (RadixPorts.diagram m (var None))) o.
Lemma sorting_step {A:Set} m u k (o:term host A):
  (forall b,m<>Answer b) -> pulse m=(u,k) -> round pos rules (sort_box m o) k (sort_box u o).
Proof.
  intros Live Tick. assert (M:let '(v,w):=pulse m in
    RadixPorts.stage (RadixPorts.diagram m (@var RadixPorts.symbol (option A) None)) w (RadixPorts.diagram v (var None))).
  { destruct m as [[|n] b|n a|b];try (apply RadixPorts.edge;reflexivity).
    - destruct (RadixPorts.status a) as [[p ->]|Busy];[apply RadixPorts.packed|].
      rewrite finish_busy by exact Busy.
      pose proof (@RadixPorts.maximal_tick a (option A) (node RadixPorts.Continue [RadixPorts.counter n;var None]) (or_introl Busy)) as R.
      destruct (RadixInteraction.tick a);exact R.
    - exfalso;eapply Live;reflexivity. }
  rewrite Tick in M;destruct M as [g [M E]]. apply box_step.
  - apply RAMPortInjection.visible;destruct m;cbn [RadixPorts.diagram exposed];auto using RadixPorts.visible.
  - rewrite visible_roots. destruct m as [n b|n t|b].
    + destruct n;reflexivity.
    + cbn [RadixPorts.diagram];rewrite RadixPorts.interface;apply RadixPorts.outlet_node.
    + exfalso;eapply Live;reflexivity.
  - exists (place Sort g);split;[|apply equivalence,E].
    eapply (available Sort RadixPorts.positive pos RadixPorts.table rules);
      [intros;reflexivity|intros p n;destruct p,n;reflexivity|exact M].
Qed.
Lemma sorting_trace {A:Set} m d w out (o:term host A) : RadixInteraction.path m d w out ->
  exists e,e<=d /\ RAMPortTrace.path pos rules (sort_box m o) e w (sort_box out o).
Proof.
  induction 1 as [m|m u d w k v T _ [e [D End]]];[exists 0;split;constructor|].
  destruct m as [n b|n t|b].
  - exists (S e);split;[lia|];eapply step;[eapply sorting_step;[discriminate|exact T]|exact End].
  - exists (S e);split;[lia|];eapply step;[eapply sorting_step;[discriminate|exact T]|exact End].
  - cbn [pulse] in T;inversion T;subst;exists e;split;[lia|exact End].
Qed.
Lemma finally_sorted {A:Set} b (o:term host A) : equivalent (sort_box (Answer b) o)
  (equation (rename Sort (RadixPorts.bucket b)) o).
Proof.
  unfold sort_box,box;eapply across;[apply forward|].
  - rewrite RAMPortInjection.boundary;cbn [RadixPorts.diagram free_names];rewrite RadixPorts.names_bucket;reflexivity.
  - cbn [RadixPorts.diagram place rename sub_graph sub_term lower].
    replace (@rename _ _ Sort (option A) (RadixPorts.bucket b)) with (raise(@rename _ _ Sort A (RadixPorts.bucket b)))
      by (rewrite <-raise_port;f_equal;apply RadixPorts.sub_bucket).
    rewrite lowered;constructor.
Qed.
