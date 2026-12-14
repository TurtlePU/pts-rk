From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState MachineRun RAMFrameLanes RAMAncestors RAMForestLevels RAMForestParent RAMForestQuery RAMForestProgram RAMForestDirectory RAMForestDriver RAMForestScope BankLayout RadixMachine FrameDriver
 NetFrontShape NetBounds NetPrecision NetStore NetScheduleBound NetFiniteRun NetKernelBudget NetWidthAnalysis RAMScaledWidth.
Import ListNotations.
Lemma limits h:16*(2^h+1)<=forest_lanes h /\1100+8*h<=forest_ports h /\512*(2^h+1)<=forest_words h /\
 2^(h+h+2)<=forest_words h /\ 8*1000*(h+1)<=forest_nodes h.
Proof. unfold forest_lanes,forest_ports,forest_words,forest_nodes;rewrite Nat.mul_add_distr_r;repeat split;lia. Qed.
Ltac syntax_row :=
 unfold front_row,row_shape;
 cbv beta iota zeta delta -[Nat.add Nat.mul Nat.sub Nat.div Nat.pow Nat.max Nat.min Nat.pred Nat.log2 Nat.log2_up scan_depth forest_lanes forest_ports forest_words forest_nodes];
 repeat first [apply conj|apply Nat.max_lub];try exact I;try solve[left;exact I|right;exact I];lia.
Ltac caps h:=destruct(limits h)as [? [? [? [? ?]]]];assert(0<2^h)by(apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia).
Lemma scan_rows h n p k:n<=forest_lanes h->p<=forest_ports h->k<=h+1->Forall(front_row h)(scan_commands n p k).
Proof. intros N P J;caps h;apply row_scan;try assumption;try lia;assert(2^k<=2^(h+h+2))by(apply Nat.pow_le_mono_r;lia);lia. Qed.
Lemma parent_table h n base r:n<=2^h->base+r<=1000+3*h->r<=h->Forall(front_row h)(RAMForestParent.table n base r).
Proof. intros N;induction r;intros B R;cbn [RAMForestParent.table];[constructor|apply Forall_app;split;[apply IHr;lia|constructor;[|constructor]]].
 caps h;assert(2^r<=2^h)by(apply Nat.pow_le_mono_r;lia);syntax_row. Qed.
Lemma parent_search h n base r tmp:n<=2^h->base+r<=1000+3*h->r<=h->tmp<=1000+3*h->Forall(front_row h)(RAMForestParent.search n base r tmp).
Proof. intros N;induction r;intros B R T;cbn [RAMForestParent.search];[constructor|constructor;[|apply IHr;lia]].
 caps h;assert(2^r<=2^h)by(apply Nat.pow_le_mono_r;lia);syntax_row. Qed.
Lemma query_table h n base r:n<=2^h->base+r<=1000+3*h->Forall(front_row h)(RAMForestQuery.table n base r).
Proof. intros N;induction r;intros B;cbn [RAMForestQuery.table];[constructor|apply Forall_app;split;[apply IHr;lia|constructor;[|constructor]]]. caps h;syntax_row. Qed.
Lemma query_rows h n base r tmp:n<=2^h->base+r<=1000+3*h->tmp<=1000+3*h->Forall(front_row h)(descend n base r tmp).
Proof. intros N;induction r;intros B T;cbn [descend];[constructor|constructor;[|apply IHr;lia]]. caps h;syntax_row. Qed.
Lemma power_rows h n p r:n<=2^h+1->p<=1000+3*h->Forall(front_row h)(powers n p r).
Proof. intros N P;unfold powers;apply Forall_forall;intros c E;apply repeat_spec in E;subst c;caps h;syntax_row. Qed.
Lemma parent_rows h n:n<=2^h->scan_depth n<=h->Forall(front_row h)(RAMForestParent.program n 100 2 (temp n) 40).
Proof. intros N S;caps h;unfold RAMForestParent.program,temp;constructor;[syntax_row|];apply Forall_app;split;[apply parent_table;lia|].
 constructor;[syntax_row|];apply Forall_app;split;[apply parent_search;lia|constructor;[syntax_row|constructor]]. Qed.
Lemma forest_rows h n:n<=2^h->scan_depth n<=h->Forall(front_row h)(forest n).
Proof. intros N S;caps h;unfold forest;apply Forall_forall;intros c In0;apply in_flat_map in In0 as [j [At In0]].
 assert(F:Forall(front_row h)(stages n j)).
 { cbn in At;repeat(destruct At as [At|At];[subst j;shelve|]);contradiction.
   Unshelve. all:cbn [stages];
   let rec walk:=lazymatch goal with
   | |- Forall _ (?a++?b)=>apply Forall_app;split;walk
   | |- Forall _ (_::_)=>constructor;[syntax_row|walk]
   | |- Forall _ []=>constructor
   | |- Forall _ (RAMForestParent.program _ _ _ _ _)=>apply parent_rows;assumption
   | |- Forall _ (powers _ _ _)=>apply power_rows;lia
   | |- Forall _ (RAMForestQuery.table _ _ _)=>apply query_table;unfold tower;lia
   | |- Forall _ (descend _ _ _ _)=>apply query_rows;unfold tower,temp;lia end in walk. }
 exact(proj1(Forall_forall _ _)F c In0). Qed.
Lemma directory_rows h n:n<=2^h->scan_depth n<=h->Forall(front_row h)(directory_program n).
Proof. intros N S;caps h;unfold directory_program;constructor;[syntax_row|];apply Forall_app;split;[apply scan_rows;lia|].
 cbn [map seq];repeat apply Forall_cons;try apply Forall_nil;syntax_row. Qed.
Lemma sanitized_rows h n:n<=2^h->Forall(front_row h)(sanitize n public).
Proof. intros N;caps h;unfold sanitize,public;cbn [map seq];repeat apply Forall_cons;try apply Forall_nil;syntax_row. Qed.
Lemma prepared_rows words k:let n:=words/4 in let h:=scan_depth n in Forall(front_row h)(preprocess words k).
Proof. intros n h;unfold preprocess;fold n;rewrite !Forall_app;split;[apply framed_shape,Nat.le_refl|];split;[apply forest_rows|split;[apply directory_rows|apply sanitized_rows]];auto using covers,Nat.le_refl. Qed.
Lemma scope_rows h n:n<=2^h->scan_depth n<=h->Forall(front_row h)(scope n).
Proof. intros N S;caps h;unfold scope,base;constructor;[syntax_row|];constructor;[syntax_row|];apply Forall_app;split;[apply query_table;lia|].
 repeat apply Forall_cons;try apply Forall_nil;try solve[syntax_row];apply Forall_app;split;[apply scan_rows;lia|constructor;[|constructor]];
 destruct n;syntax_row. Qed.
