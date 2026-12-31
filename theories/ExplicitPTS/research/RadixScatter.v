From PTSrk.ExplicitPTS.research Require RadixGuarded.
From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Sorting.Sorted Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector PRAMRadix GroupMachine RAMPortGraph
 RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortExposure.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixOrder RadixPorts
 RadixWork RadixLevelGather.
From PTSrk.ExplicitPTS.research Require RadixSortedRead.
Import ListNotations.
Set Implicit Arguments.

(** A requester owns one return slot. The home field lives only in the
    cursor. Two equal answer payloads can travel to different slots. *)
Fixpoint addressed h start (values:list bytes) : list (cursor bytes) :=
 match values with []=>[] | v::rest=>(digits h start,v)::addressed h (S start) rest end.
Lemma home_values h values : forall start,map snd (addressed h start values)=values.
Proof. induction values;cbn;auto;intro;now rewrite IHvalues. Qed.
Lemma home_ids h values : forall start, start+length values<=2^h ->
 map (value (@fst bytes bytes)) (addressed h start values)=seq start (length values).
Proof.
 induction values;intros start Cap;cbn [length addressed seq map];[reflexivity|].
 unfold value at 1;cbn [fst];rewrite digits_number by (cbn [length] in Cap;lia).
 f_equal;apply IHvalues;cbn [length] in Cap;lia.
Qed.
Lemma home_width h values : forall start,Forall (fun p:cursor bytes=>length(fst p)=h) (addressed h start values).
Proof. induction values;intro;cbn;constructor;[apply digits_length|apply IHvalues]. Qed.

Definition moving j (r:cursor bytes) : cursor bytes := (skipn j (fst r),snd r).
Lemma pop_moving j r :
 pop_bit (moving j r)=(digit fst j r,moving (S j) r).
Proof.
 unfold moving,digit,value;try rewrite next_digit.
 replace (skipn (S j) (fst r)) with (tl(skipn j (fst r))).
 - destruct (skipn j(fst r));reflexivity.
 - generalize (fst r);induction j;intros [|x xs];cbn;auto.
Qed.
Lemma select_moving j b xs :
 selected pop_bit b (map (moving j) xs)=map (moving (S j)) (filter (fun a=>Bool.eqb (digit fst j a) b) xs).
Proof.
 induction xs as [|x xs IH];[reflexivity|]. cbn [map];unfold selected in *;cbn [filter].
 rewrite pop_moving;cbn [fst];destruct (Bool.eqb (digit fst j x) b);cbn [map];
   rewrite ?pop_moving, IH;reflexivity.
Qed.
Lemma private_sort_contents h (t:bank bytes) :
 opt_contents(Nat.iter h (pass_map (@pop_bit bytes)) t)=
 map (moving h) (sorted_values fst h (opt_contents t)).
Proof.
 induction h as [|j IH].
 - cbn [Nat.iter sorted_values]. symmetry;replace (map (moving 0) (opt_contents t)) with (map (fun a=>a) (opt_contents t));[apply map_id|apply map_ext;intros [a b];reflexivity].
 - rewrite Nat.iter_succ;cbn [sorted_values];rewrite pass_map_contents,IH,!select_moving.
   unfold split_values;rewrite map_app.
   assert (F:forall a:cursor bytes,Bool.eqb (digit fst j a) false=negb(digit fst j a))
     by (intro a;destruct (digit fst j a);reflexivity).
   assert (G:forall a:cursor bytes,Bool.eqb (digit fst j a) true=digit fst j a)
     by (intro a;destruct (digit fst j a);reflexivity).
   now rewrite (filter_ext _ _ F),(filter_ext _ _ G).
Qed.

Theorem returned_contents h input expected :
 length expected<=2^h -> Permutation (opt_contents input) (addressed h 0 expected) ->
 let out:=Nat.iter h (pass_map (@pop_bit bytes)) input in
 opt_contents out=map (fun v=>(@nil bool,v)) expected.
Proof.
 intros Cap P out;unfold out;rewrite private_sort_contents. set (xs:=opt_contents input) in *.
 set (ys:=sorted_values fst h xs).
 assert (Reorder:Permutation (addressed h 0 expected) ys).
 { eapply Permutation_trans;[exact (Permutation_sym P)|apply RadixOrder.sorted_permutation]. }
 assert (Widths:Forall (fun p:cursor bytes=>length(fst p)=h) xs)
   by (eapply Permutation_Forall;[exact(Permutation_sym P)|apply home_width]).
 assert (Ordered:StronglySorted Nat.le (map (value (@fst bytes bytes)) ys)).
 { unfold ys;rewrite numeric_values;apply radix_sorted,Forall_forall;intros x I.
   apply in_map_iff in I as [a [<- I]];unfold value;pose proof (word_range (fst a)) as R.
   eapply Nat.lt_le_trans;[exact R|];apply Nat.pow_le_mono_r;[lia|apply Nat.eq_le_incl;exact (proj1(Forall_forall _ _) Widths a I)]. }
 pose proof (@home_ids h expected 0 Cap) as E. cbn [Nat.add] in E.
 assert (Sorted:addressed h 0 expected=ys).
 { apply (@same_order _ (value (@fst bytes bytes)));[rewrite E;apply seq_NoDup| |exact Reorder].
   apply GroupMachine.sorted_permutation;[rewrite E;apply ordered_seq|exact Ordered|now apply Permutation_map]. }
 rewrite <-Sorted;rewrite <-(@home_values h expected 0) at 2;rewrite map_map.
 apply map_ext_in;intros [k v] M;unfold moving;cbn [fst snd];rewrite skipn_all2;[reflexivity|].
 pose proof (proj1(Forall_forall _ _) (@home_width h expected 0) (k,v) M);cbn in H;lia.
Qed.

Set Universe Polymorphism.
Lemma sub_counter {A B:Set} (f:A->term RadixPorts.symbol B) h :
 sub_term f (RadixPorts.counter h)=RadixPorts.counter h.
Proof. induction h;cbn [RadixPorts.counter sub_term map];congruence. Qed.

(** Any finite host containing the original sorting alphabet can start
    this phase directly at an Iterate agent and keep its own continuation
    on the single output wire. *)
Section Host.
Context {S:Set} (sort:RadixPorts.symbol->S)
 (pos:S->bool) (rules:RAMPortGraph.table@{Set Set Set Set} S).
Hypotheses (polar:forall s,pos(sort s)=RadixPorts.positive s)
 (table_in:forall p n,rules(sort p)(sort n)=option_map (place sort) (RadixPorts.table p n)).

Definition scatter_start {A:Set} h input (o:term S A) :=
 equation (rename sort (RadixPorts.counter h))
   (node (sort RadixPorts.Iterate) [rename sort (RadixPorts.bucket input);o]).
Definition scatter_end {A:Set} output (o:term S A) :=
 equation (rename sort (RadixPorts.bucket output)) o.
Definition bridge {A:Set} m (o:term S A) := fresh(beside
  (equation(var None)(raise o)) (place sort (RadixPorts.diagram m (var None)))).

Lemma interior m u k : (forall b,m<>Answer b) -> pulse m=(u,k) -> forall (A:Set),
 RadixPorts.stage (RadixPorts.diagram m (@var RadixPorts.symbol (option A) None)) k
                  (RadixPorts.diagram u (var None)).
Proof.
 intros Active Tick A.
 assert (M:let '(v,w):=pulse m in RadixPorts.stage
      (RadixPorts.diagram m (@var RadixPorts.symbol (option A) None)) w (RadixPorts.diagram v (var None))).
 { destruct m as [[|n] b|n t|b];try (apply RadixPorts.edge;reflexivity).
   - destruct (RadixPorts.status t) as [[p ->]|Busy];[apply RadixPorts.packed|].
     rewrite finish_busy by exact Busy.
     pose proof (@RadixPorts.maximal_tick t (option A)
       (node RadixPorts.Continue [RadixPorts.counter n;var None]) (or_introl Busy)) as R.
     destruct (RadixInteraction.tick t);exact R.
   - exfalso;eapply Active;reflexivity. }
 now rewrite Tick in M.
Qed.

Lemma bridge_step {A:Set} m u k (o:term S A) :
 (forall b,m<>Answer b) -> pulse m=(u,k) ->
 round pos rules (bridge m o) k (bridge u o).
Proof.
 intros Active Tick;destruct (@interior m u k Active Tick A) as [g [M E]].
 assert (Open:exposed(place sort (RadixPorts.diagram m (@var RadixPorts.symbol (option A) None)))).
 { apply RAMPortInjection.visible;destruct m;cbn [RadixPorts.diagram exposed];auto using RadixPorts.visible. }
 assert (Roots: root_wires(place sort (RadixPorts.diagram m (@var RadixPorts.symbol (option A) None)))=[]).
 { rewrite visible_roots;destruct m as [n b|n t|b];[destruct n;reflexivity| |exfalso;eapply Active;reflexivity].
   cbn [RadixPorts.diagram];rewrite RadixPorts.interface;apply RadixPorts.outlet_node. }
 eapply sweep;[constructor| | |].
 - unfold bridge;split;[split;[exact I|exact Open]|].
   cbn [root_wires root_names];rewrite Roots,app_nil_r,roots_raised;
     cbn [List.app occurrences filter length];change (Datatypes.S(occurrences(map Some(root_names o)))<=1).
   rewrite none_raised;lia.
 - apply inside;apply independent with (i:=0)(j:=k);[apply skip;reflexivity|].
   eapply (available sort RadixPorts.positive pos RadixPorts.table rules);eassumption.
 - apply under_wire,components;[constructor|apply equivalence,E].
Qed.

Lemma bridge_path {A:Set} m d w out (o:term S A) : RadixInteraction.path m d w out ->
 exists e,e<=d /\ RAMPortTrace.path pos rules (bridge m o) e w (bridge out o).
Proof.
 induction 1 as [m|m u d w k v T _ [e [D End]]];[exists 0;split;constructor|].
 destruct m as [n b|n t|b].
 - exists (Datatypes.S e);split;[lia|];eapply RAMPortTrace.step;[eapply bridge_step;[discriminate|exact T]|exact End].
 - exists (Datatypes.S e);split;[lia|];eapply RAMPortTrace.step;[eapply bridge_step;[discriminate|exact T]|exact End].
 - cbn [pulse] in T;inversion T;subst;exists e;split;[lia|exact End].
Qed.

Lemma lower_bucket {A:Set} b (o:term S A) :
 sub_term(lower o)(@rename _ _ sort (option A) (RadixPorts.bucket b))=rename sort (RadixPorts.bucket b).
Proof.
 replace (@rename _ _ sort (option A) (RadixPorts.bucket b)) with (raise(@rename _ _ sort A (RadixPorts.bucket b)))
  by (rewrite <-raise_port;f_equal;apply RadixPorts.sub_bucket).
 apply lowered.
Qed.
Lemma lower_counter {A:Set} h (o:term S A) :
 sub_term(lower o)(@rename _ _ sort (option A) (RadixPorts.counter h))=rename sort (RadixPorts.counter h).
Proof.
 replace (@rename _ _ sort (option A) (RadixPorts.counter h)) with (raise(@rename _ _ sort A (RadixPorts.counter h)))
  by (rewrite <-raise_port;f_equal;apply sub_counter).
 apply lowered.
Qed.

Lemma counter_closed {A:Set} h : names (@RadixPorts.counter A h)=[].
Proof. induction h;cbn [RadixPorts.counter names flat_map List.app];rewrite ?IHh;reflexivity. Qed.
Lemma starting {A:Set} h input (o:term S A) : equivalent (bridge (Loop h input) o) (scatter_start h input o).
Proof.
 unfold bridge;eapply across;[apply forward|].
 - rewrite RAMPortInjection.boundary;cbn [RadixPorts.diagram free_names names flat_map List.app];rewrite counter_closed,RadixPorts.names_bucket;reflexivity.
 - cbn [RadixPorts.diagram place rename sub_graph sub_term map lower].
   rewrite lower_counter,lower_bucket;constructor.
Qed.
Lemma ending {A:Set} output (o:term S A) : equivalent (bridge (Answer output) o) (scatter_end output o).
Proof.
 unfold bridge;eapply across;[apply forward|].
 - rewrite RAMPortInjection.boundary;cbn [RadixPorts.diagram free_names];rewrite RadixPorts.names_bucket;reflexivity.
 - cbn [RadixPorts.diagram place rename sub_graph sub_term lower];rewrite lower_bucket;constructor.
Qed.
Lemma change_endpoints {A:Set} (g g' z z':graph S A) d w : 0<d ->
 RAMPortTrace.path pos rules g d w z -> equivalent g' g -> equivalent z z' ->
 RAMPortTrace.path pos rules g' d w z'.
Proof.
 intros D P;revert D g' z';induction P as [g|g mid k d w z R Rest IH];intros D x y B E;[lia|].
 destruct d as [|d].
 - inversion Rest;subst;econstructor;[eapply reroute;[exact B|exact R|exact E]|constructor].
 - econstructor;[eapply reroute;[exact B|exact R|constructor]|apply IH;[lia|constructor|exact E]].
Qed.

Definition returned h (input:bank bytes) := Nat.iter h (pass_map (@pop_bit bytes)) input.

(** The operation and its physical endpoint do not depend on a logical
    numbering invariant. That invariant supplies the home-order result below. *)
Theorem guarded_scatter {A:Set} h input (o:term S A) :
 exists d w,
   RadixScatterNextParallel.trail pos rules (scatter_start h input o) d w (scatter_end (returned h input) o) /\
   d<=1+h*(3*(opt_height input+h)+4) /\
   h*opt_leaves input+1<=w<=1+h*(5*opt_leaves input+3).
Proof.
 destruct (sort_execution h input) as [e [w [Run [D W]]]].
 assert (Guard:forall m d w out, RadixInteraction.path m d w out ->
  exists k,k<=d /\ RadixScatterNextParallel.trail RadixPorts.positive RadixPorts.table
    (RadixPorts.diagram m (@var RadixPorts.symbol (option A) None)) k w
    (RadixPorts.diagram out (var None))).
 { intros m d v out H;induction H as [m|m u d residual k v T _ [l [L End]]];[exists 0;split;constructor|].
   assert (Status:(exists b,m=Answer b) \/ (forall b,m<>Answer b)) by (destruct m;[right|right|left];eauto;discriminate).
   destruct Status as [[b B]|Act].
   - subst m;cbn [pulse] in T;inversion T;subst;exists l;split;[lia|exact End].
   - destruct (@interior m u k Act T A) as [g [M E]].
     exists (Datatypes.S l);split;[lia|].
     eapply RadixScatterNextParallel.step_closed;[|exact End].
     eapply RadixScatterNextParallel.invisible;[constructor| | |exact M|exact E].
     + destruct m;cbn [RadixPorts.diagram exposed];auto using RadixPorts.visible.
     + destruct m as [n b|n t|b];[destruct n;reflexivity| |exfalso;eapply Act;reflexivity].
       cbn [RadixPorts.diagram];rewrite RadixPorts.interface;apply RadixPorts.outlet_node. }
 destruct (Guard _ _ _ _ Run) as [d [Time Path]].
 pose proof (@RadixGuarded.install _ _ sort _ pos _ rules polar table_in (option A) A
   (lower o) _ _ _ _ Path) as G.
 unfold RAMPortGraft.graft in G;cbn [RadixPorts.diagram place rename sub_graph sub_term map lower] in G.
 rewrite lower_counter,!lower_bucket in G.
 exists d,w;split;[exact G|split;[lia|exact W]].
Qed.

Theorem scatter_run {A:Set} h input (o:term S A) :
 exists d w,
   RAMPortTrace.path pos rules (scatter_start h input o) d w (scatter_end (returned h input) o) /\
   d<=1+h*(3*(opt_height input+h)+4) /\
   h*opt_leaves input+1<=w<=1+h*(5*opt_leaves input+3).
Proof. destruct(guarded_scatter h input o)as[d[w[R C]]].
 exists d,w;split;[apply RadixScatterNextParallel.actual,R|exact C]. Qed.

Lemma addressed_count h input expected :
 Permutation (opt_contents input) (addressed h 0 expected) -> opt_leaves input=length expected.
Proof.
 intros P;pose proof (Permutation_length P) as H;rewrite opt_length in H;rewrite H.
 rewrite <-(@home_values h expected 0) at 2;now rewrite length_map.
Qed.

Theorem scatter_ports {A:Set} h input expected (o:term S A) :
 length expected<=2^h -> Permutation (opt_contents input) (addressed h 0 expected) ->
 exists output d w,
   RAMPortTrace.path pos rules (scatter_start h input o) d w (scatter_end output o) /\
   d<=1+h*(3*(opt_height input+h)+4) /\
   h*length expected+1<=w<=1+h*(5*length expected+3) /\
   opt_contents output=map (fun v=>(@nil bool,v)) expected.
Proof.
 intros Cap P;destruct (scatter_run h input o) as [d [w [Path [D W]]]].
 rewrite (addressed_count h input expected P) in W.
 exists (returned h input),d,w;split;[exact Path|];split;[exact D|].
 split;[exact W|now apply returned_contents].
Qed.

Definition idle (v:bytes) : cursor bytes := ([],v).
Definition stored (vs:option(rope bytes)) : bank bytes := option_map (RadixSortedRead.rmap idle) vs.

Lemma empty_keys (t:rope(cursor bytes)) : Forall (fun p=>fst p=[]) (seq_of t) ->
 RadixSortedRead.rmap idle (RadixSortedRead.rmap (@snd bytes bytes) t)=t.
Proof.
 induction t as [[k v]|l L r R];intros Clear.
 - inversion Clear as [|? ? Key _];cbn [fst] in Key;subst;reflexivity.
 - cbn [seq_of] in Clear;apply Forall_app in Clear as [Cl Cr].
   cbn [RadixSortedRead.rmap];rewrite L,R by assumption;reflexivity.
Qed.

(** The return sort itself produces an ordinary rope of idle rows, available
    directly to the host continuation. The proof changes the representation
    by equality of port terms and consumes no extra graph round. *)
Theorem scatter_table {A:Set} h input expected (o:term S A) :
 length expected<=2^h -> Permutation (opt_contents input) (addressed h 0 expected) ->
 exists values d w,
   RAMPortTrace.path pos rules (scatter_start h input o) d w (scatter_end (stored values) o) /\
   opt_contents values=expected /\ opt_height values<=opt_height input+h /\
   d<=1+h*(3*(opt_height input+h)+4) /\
   h*length expected+1<=w<=1+h*(5*length expected+3).
Proof.
 intros Cap P;destruct (scatter_run h input o) as [d [w [Path [D W]]]].
 rewrite (addressed_count h input expected P) in W.
 pose proof (returned_contents h input expected Cap P) as E.
 pose proof (RadixSortedRead.iter_shape h input) as [_ H].
 fold (returned h input) in E,H. set (out:=returned h input) in *.
 exists (option_map (RadixSortedRead.rmap (@snd bytes bytes)) out),d,w.
 destruct out as [t|].
 - change (seq_of t=map idle expected) in E.
   assert (Clear:Forall (fun p:cursor bytes=>fst p=[]) (seq_of t)).
   { rewrite E,Forall_map;apply Forall_forall;intros;reflexivity. }
   unfold stored;cbn [option_map];rewrite (empty_keys t Clear).
   split;[exact Path|]. cbn [opt_contents opt_height] in *.
   split.
   + rewrite RadixSortedRead.mapped_contents. etransitivity;[apply (f_equal (@map _ _ (@snd bytes bytes)) E)|]. rewrite map_map;apply map_id.
   + rewrite (proj2 (RadixSortedRead.mapped_shape (@snd bytes bytes) t)). auto.
 - change ([]=map idle expected) in E. symmetry in E;apply map_eq_nil in E;subst expected.
   cbn [option_map stored opt_contents opt_height] in *;auto.
Qed.
End Host.

Print Assumptions returned_contents.
Print Assumptions scatter_run.
Print Assumptions scatter_ports.
Print Assumptions scatter_table.
