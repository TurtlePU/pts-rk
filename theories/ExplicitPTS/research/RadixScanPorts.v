From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixScan.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

(** [StartDown] is the continuation between the two traversals. Every
    saved summary is in the finite set of tags [None, Some false, Some true]. *)
Inductive symbol : Set := Item (x:tag) | Branch (s:tag) | Value (s:tag)
 | Run (m:mode) | JoinLeft | JoinRight (s:tag) | StartDown (p:tag).
Definition positive s := match s with Item _|Branch _|Value _ => true | _=>false end.
Definition aux s := match s with Item _=>0 | Branch _|JoinLeft|JoinRight _=>2 | _=>1 end.
Definition table (p n:symbol) : option(graph symbol nat) :=
  match p,n with
  | Item x,Run m=>let y:=hit m x in Some(equation(node (Value y)[node (Item y) []])(var 0))
  | Branch s,Run m=>Some (fresh (beside
      (equation (var (Some 0)) (node (Run (left_mode m)) [node JoinLeft [var None;var (Some 2)]]))
      (equation (var (Some 1)) (node (Run (right_mode m s)) [var None]))))
  | Value s,JoinLeft=>Some(equation(var 1)(node (JoinRight s) [var 0;var 2]))
  | Value r,JoinRight l=>Some(equation(node (Value(newer l r))[node (Branch l)[var 1;var 0]])(var 2))
  | Value _,StartDown init=>Some(equation(var 0)(node (Run(Down init))[var 1]))
  | _,_=>None end.
Definition checked p n := match table p n with None=>true|Some g=>
  positive p && negb(positive n) && conserved (free_names g) (seq 0 (aux p+aux n)) &&
  bound_ok g && graph_arity aux g && (size g<=?3) end.
Lemma all_rules p n : checked p n=true.
Proof. destruct p,n;repeat match goal with m:mode |- _=>destruct m | x:tag |- _=>destruct x as [[|]|] end;reflexivity. Qed.
Theorem signature : rules_well_formed positive aux table 3.
Proof.
  intros p n rhs T. pose proof (all_rules p n) as H.
  unfold checked in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
  destruct H as [[[[[P N] F] B] A] L]. repeat split;auto using conservation,internal_ok.
Qed.

Fixpoint tree {A:Set} (t:bank) : term symbol A :=
  match t with Lane x=>node (Item x) [] | Fork s l r=>node (Branch s) [tree l;tree r] end.
Definition reply {A:Set} (p:result) : term symbol A :=node (Value (fst p)) [tree(snd p)].
Definition waiting {A:Set} (p:result) (o:term symbol A) :=node (JoinRight(fst p)) [tree(snd p);o].
Fixpoint draw {A:Set} (t:task) (o:term symbol A) : graph symbol A :=
  match t with
  | Visit m b=>equation (tree b) (node (Run m) [o])
  | Returned p=>equation (reply p) o
  | Parallel l r=>fresh (beside (draw l (node JoinLeft [var None;raise o])) (draw r (var None)))
  | Await p r=>draw r (waiting p o)
  end.

Lemma sub_tree {A B:Set}(f:A->term symbol B)t:sub_term f (tree t)=tree t.
Proof. induction t;cbn;congruence. Qed.
Lemma sub_draw {A B:Set}(f:A->term symbol B)t o:sub_graph f (draw t o)=draw t (sub_term f o).
Proof.
  revert A B f o. induction t;intros A B f o;cbn [draw sub_graph sub_term map reply waiting];
    rewrite ?sub_tree,?IHt1,?IHt2,?IHt;try reflexivity.
  - cbn [sub_term map up];now rewrite raised.
  - cbn [waiting sub_term map];now rewrite sub_tree.
Qed.
Lemma names_tree {A:Set} t : RAMPortGraph.names (@tree A t)=[].
Proof. induction t;cbn;rewrite ?IHt1,?IHt2;reflexivity. Qed.
Lemma boundary {A:Set} t (o:term symbol A) : free_names (draw t o)=RAMPortGraph.names o.
Proof.
  revert A o;induction t;intros A o;cbn [draw free_names RAMPortGraph.names flat_map List.app reply waiting];
    rewrite ?IHt,?IHt1,?IHt2,?names_tree,?app_nil_r;try reflexivity.
  - cbn [RAMPortGraph.names flat_map List.app];rewrite app_nil_r,wires_raised.
    change (unbind ((None::map Some (RAMPortGraph.names o))++[None])=RAMPortGraph.names o).
    rewrite unbind_app;cbn [unbind flat_map List.app];change (unbind (map Some (RAMPortGraph.names o))++[]=RAMPortGraph.names o).
    now rewrite slots_raised,app_nil_r.
  - cbn [waiting RAMPortGraph.names flat_map];now rewrite names_tree,app_nil_r.
Qed.
Definition outlet {A:Set} (t:task)(o:term symbol A) := match t with Returned _=>root_names o | _=>[] end.
Lemma outlet_node {A:Set} t s (xs:list(term symbol A)):outlet t (node s xs)=[].
Proof. destruct t;reflexivity. Qed.
Lemma outlet_wire {A:Set} t:unbind(outlet t (@var symbol (option A) None))=[].
Proof. destruct t;reflexivity. Qed.
Lemma outlet_once {A:Set} t:occurrences(outlet t (@var symbol (option A) None))<=1.
Proof. destruct t;cbn;lia. Qed.
Lemma tree_agent {A:Set} t : root_names (@tree A t)=[]. Proof. destruct t;reflexivity. Qed.
Lemma interface {A:Set} t (o:term symbol A) : root_wires (draw t o)=outlet t o.
Proof.
  revert A o;induction t;intros A o;cbn [draw root_wires outlet root_names reply waiting];
    rewrite ?tree_agent,?IHt,?IHt1,?IHt2,?outlet_node;try reflexivity.
  - apply outlet_wire.
  - apply outlet_node.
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
  replace (waiting p (raise o)) with (raise (waiting p o)).
  - cbn [draw];apply coupled.
  - unfold raise,waiting;cbn [sub_term map];now rewrite sub_tree.
Qed.
Lemma entered {A:Set} m t (o:term symbol A) :
  let '(t',w):=tick (Visit m t) in stage (draw (Visit m t) o) w (draw t' o).
Proof.
  destruct t;apply edge;try reflexivity.
  cbn [draw tree encounter positive table option_map tick sub_graph sub_term map up load nth List.app].
  unfold raise;rewrite ?sub_tree;reflexivity.
Qed.
Lemma received_left {A:Set} p (r o:term symbol A):
  stage (draw (Returned p) (node JoinLeft [r;o])) 1 (equation r (waiting p o)).
Proof. apply edge;reflexivity. Qed.
Lemma received_right {A:Set} p q (o:term symbol A):
  stage (draw (Returned q) (waiting p o)) 1 (draw (Returned (join p q)) o).
Proof. apply edge;reflexivity. Qed.
Lemma status t : (exists p,t=Returned p) \/ busy t.
Proof. destruct t;cbn [busy];eauto. Qed.
Theorem maximal_tick t : forall (A:Set)(o:term symbol A),
  (busy t \/ exists i,o=var i) ->
  let '(u,w):=tick t in stage (draw t o) w (draw u o).
Proof.
  induction t as [m b|p|l L r R|p r R];intros A o B.
  - apply entered.
  - destruct B as [[]|[i ->]]. apply still;reflexivity.
  - specialize (R (option A) (var None) (or_intror (ex_intro _ None eq_refl))).
    destruct (status l) as [[p ->]|Busy].
    + cbn [tick];destruct (tick r) as [v w];cbn [draw];eapply after.
      * eapply forked with (i:=1) (j:=w);[apply received_left|exact R].
      * apply arrive.
    + rewrite parallel_busy by exact Busy.
      specialize (L (option A) (node JoinLeft [var None;raise o]) (or_introl Busy)).
      destruct (tick r),(tick l);apply forked;assumption.
  - destruct (status r) as [[q ->]|Busy];[apply received_right|].
    rewrite await_busy by exact Busy. specialize (R A (waiting p o) (or_introl Busy)).
    destruct (tick r);exact R.
Qed.
Lemma trace {A:Set} t d w x (o:term symbol A): finishes t d w x ->
  path positive table (draw t o) d w (draw (Returned x) o).
Proof.
  induction 1 as [x|t u d w k x Busy T F IH];[constructor|].
  pose proof (@maximal_tick t A o (or_introl Busy)) as S. rewrite T in S.
  destruct S as [g [R E]]. eapply step;[eapply sweep;[constructor|apply visible|exact R|exact E]|exact IH].
Qed.
Definition start {A:Set} t init (o:term symbol A) := draw (Visit Up t) (node (StartDown init) [o]).
Theorem verified_scan {A:Set} t init (i:A) : exists out d w,
  path positive table (start t init (var i)) d w (draw (Returned out) (var i)) /\
  seq_of(snd out)=scan_list init (seq_of t) /\ d<=6*height t+3 /\ w+5=8*leaves t.
Proof.
  destruct (traverse_run t Up) as [d [v [Go [D V]]]].
  set (annotated:=traverse Up t).
  destruct (traverse_run (snd annotated) (Down init)) as [e [u [Finish [E U]]]].
  exists (traverse (Down init) (snd annotated)),(d+(1+e)),(v+(1+u)).
  split.
  - unfold start;eapply link;[apply trace,Go|]. eapply step;[|apply trace,Finish].
    apply firing;reflexivity.
  - split;[apply scan_contents|]. destruct (shape t Up) as [L H].
    unfold annotated in *;rewrite L in U;rewrite H in E;lia.
Qed.
Print Assumptions signature.
Print Assumptions verified_scan.
