From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortRuleIntegrity.
From PTSrk.ExplicitPTS.research Require RadixPorts RadixRankPorts RadixAdjacentPorts RadixDensePorts RadixReplyPorts RadixScatterPairPorts RadixScatterNext RadixGatherSeedPorts RadixDriveRules RadixGatherDirectoryPorts RadixVerdictPorts RadixLoadRules.
From PTSrk.ExplicitPTS Require Import NetNativeRules NetPortNative.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive symbol:Set:=Adj(s:RadixAdjacentPorts.symbol)|Lookup(c:RadixReplyPorts.control)|Pair(c:RadixScatterPairPorts.cmd)|Next(c:RadixScatterNext.cmd)|Init(c:RadixGatherSeedPorts.cmd)|Drive(c:RadixDriveRules.control)|BuildDir(c:RadixGatherDirectoryPorts.cmd)|Verdict(c:RadixVerdictPorts.cmd)|Load(c:RadixLoadRules.cmd).
Definition sort s:=Adj(RadixAdjacentPorts.sort_label s).
Definition gather s:=match s with RadixReplyPorts.Sort a=>sort a|RadixReplyPorts.Cmd c=>Lookup c|RadixReplyPorts.Pair c=>Pair c end.
Definition next s:=match s with RadixScatterNext.Rank a=>Adj(RadixAdjacentPorts.R a)|RadixScatterNext.Sort a=>sort a|RadixScatterNext.Cmd c=>Next c end.
Definition seed_rank s:=Adj(RadixAdjacentPorts.R s).
Definition init s:=match s with RadixGatherSeedPorts.R a=>seed_rank a|RadixGatherSeedPorts.C c=>Init c end.
Definition directory s:=match s with
 |RadixGatherDirectoryPorts.R a=>seed_rank a|RadixGatherDirectoryPorts.C c=>BuildDir c
 |RadixGatherDirectoryPorts.X RadixGatherDirectoryPorts.QLeaf=>Next RadixScatterNext.QLeaf
 |RadixGatherDirectoryPorts.X RadixGatherDirectoryPorts.QFork=>Next RadixScatterNext.QFork
 |RadixGatherDirectoryPorts.X RadixGatherDirectoryPorts.DirLeaf=>Pair RadixScatterPairPorts.DirCell
 |RadixGatherDirectoryPorts.X RadixGatherDirectoryPorts.DirFork=>Pair RadixScatterPairPorts.DirFork
 |RadixGatherDirectoryPorts.X RadixGatherDirectoryPorts.More=>Drive RadixDriveRules.More
 |RadixGatherDirectoryPorts.X RadixGatherDirectoryPorts.Fields=>Drive RadixDriveRules.Fields end.
Definition as_directory s:=match s with Adj(RadixAdjacentPorts.R a)=>Some(RadixGatherDirectoryPorts.R a)
 |BuildDir c=>Some(RadixGatherDirectoryPorts.C c)|_=>None end.
Definition as_init s:=match s with Adj(RadixAdjacentPorts.R a)=>Some(RadixGatherSeedPorts.R a)
 |Init c=>Some(RadixGatherSeedPorts.C c)|_=>None end.
Definition positive s:=match s with Adj a=>RadixAdjacentPorts.positive a|Lookup c=>RadixReplyPorts.positive(RadixReplyPorts.Cmd c)
 |Pair c=>RadixScatterPairPorts.positive(RadixScatterPairPorts.Cmd c)|Next c=>RadixScatterNext.positive(RadixScatterNext.Cmd c)
 |Init c=>RadixGatherSeedPorts.positive(RadixGatherSeedPorts.C c)|Drive c=>RadixDriveRules.positive c|BuildDir c=>RadixGatherDirectoryPorts.positive(RadixGatherDirectoryPorts.C c)|Load c=>RadixLoadRules.positive c|Verdict c=>RadixVerdictPorts.positive(RadixVerdictPorts.C c) end.
Definition arity s:=match s with Adj a=>RadixAdjacentPorts.arity a|Lookup c=>RadixReplyPorts.aux(RadixReplyPorts.Cmd c)
 |Pair c=>RadixScatterPairPorts.aux(RadixScatterPairPorts.Cmd c)|Next c=>RadixScatterNext.aux(RadixScatterNext.Cmd c)
 |Init c=>RadixGatherSeedPorts.aux(RadixGatherSeedPorts.C c)|Drive c=>RadixDriveRules.arity c|BuildDir c=>RadixGatherDirectoryPorts.aux(RadixGatherDirectoryPorts.C c)|Load c=>RadixLoadRules.arity c|Verdict c=>RadixVerdictPorts.arity(RadixVerdictPorts.C c) end.

Definition as_sort a :=match a with
 |RadixAdjacentPorts.R(RadixRankPorts.Lane false)=>Some RadixPorts.Single |RadixAdjacentPorts.R(RadixRankPorts.Branch false false false)=>Some RadixPorts.Branch
 |RadixAdjacentPorts.R RadixRankPorts.End=>Some RadixPorts.EndKey |RadixAdjacentPorts.R(RadixRankPorts.Bit b)=>Some(RadixPorts.Digit b)
 |RadixAdjacentPorts.SortOp s=>match s with RadixPorts.Single|RadixPorts.Branch|RadixPorts.EndKey|RadixPorts.Digit _=>None|_=>Some s end
 |_=>None end.
Definition verdict s:=match s with RadixVerdictPorts.S a=>sort a|RadixVerdictPorts.C c=>Verdict c end.
Definition as_verdict s:=match s with Adj a=>option_map RadixVerdictPorts.S(as_sort a)|Verdict c=>Some(RadixVerdictPorts.C c)|_=>None end.
Definition as_gather s:=match s with Adj a=>option_map RadixReplyPorts.Sort (as_sort a)
 |Lookup c=>Some(RadixReplyPorts.Cmd c)|Pair c=>Some(RadixReplyPorts.Pair c)|_=>None end.
Definition as_rank s:=match s with Adj(RadixAdjacentPorts.R a)=>Some(RadixScatterNext.Rank a)|Next c=>Some(RadixScatterNext.Cmd c)|_=>None end.
Definition as_next_sort s:=match s with Adj a=>option_map RadixScatterNext.Sort(as_sort a)|Next c=>Some(RadixScatterNext.Cmd c)|_=>None end.

Definition lookup_row {L:Set}(i:L->symbol)(decode:symbol->option L)
 (src:L->L->option(graph@{Set Set Set Set} L nat)) p n :=
 match decode p,decode n with Some x,Some y=>option_map(place i)(src x y)|_,_=>None end.
Definition fallback {X} (x y:option X):=match x with Some a=>Some a|None=>y end.
Definition drive_source p:=match p with
 |Adj(RadixAdjacentPorts.R(RadixRankPorts.Lane b))=>Some(RadixDriveRules.RankLeaf b)
 |Adj(RadixAdjacentPorts.R(RadixRankPorts.Branch c o a))=>Some(RadixDriveRules.RankFork c o a)
 |Next(RadixScatterNext.Out true)=>Some RadixDriveRules.Banks
 |Drive c=>Some(RadixDriveRules.Plan c)|_=>None end.
Definition drive_symbol p:=match p with
 |RadixDriveRules.RankLeaf b=>seed_rank(RadixRankPorts.Lane b)
 |RadixDriveRules.RankFork c o a=>seed_rank(RadixRankPorts.Branch c o a)
 |RadixDriveRules.Banks=>Next(RadixScatterNext.Out true)|RadixDriveRules.Plan c=>Drive c end.
Definition drive_table:=RadixDriveRules.table (fun b=>seed_rank(RadixRankPorts.Lane b))
 (fun c o a=>seed_rank(RadixRankPorts.Branch c o a)) (sort RadixPorts.Iterate) (Lookup RadixReplyPorts.Open)
 (Lookup RadixReplyPorts.Next) (Lookup RadixReplyPorts.ToSort) (Pair RadixScatterPairPorts.Begin)
 (Pair RadixScatterPairPorts.ToRank) (Adj RadixAdjacentPorts.StartKeys) (Adj RadixAdjacentPorts.StartRank)
 (Next RadixScatterNext.Build) Drive.
Definition drive_row p n:=match drive_source p with Some x=>drive_table x n|None=>None end.
Definition load_source p:=match p with
 |Drive RadixDriveRules.Stop=>Some RadixLoadRules.Stop|Drive RadixDriveRules.More=>Some RadixLoadRules.More
 |Drive RadixDriveRules.Complete=>Some RadixLoadRules.Complete|Drive RadixDriveRules.Keep=>Some RadixLoadRules.Keep
 |Drive RadixDriveRules.Empty=>Some RadixLoadRules.Empty|Verdict(RadixVerdictPorts.Answer true)=>Some RadixLoadRules.Ack
 |Next(RadixScatterNext.Out true)=>Some RadixLoadRules.Banks|Load c=>Some(RadixLoadRules.Own c)|_=>None end.
Definition load_symbol p:=match p with RadixLoadRules.Stop=>Drive RadixDriveRules.Stop
 |RadixLoadRules.More=>Drive RadixDriveRules.More|RadixLoadRules.Complete=>Drive RadixDriveRules.Complete
 |RadixLoadRules.Keep=>Drive RadixDriveRules.Keep|RadixLoadRules.Empty=>Drive RadixDriveRules.Empty
 |RadixLoadRules.Ack=>Verdict(RadixVerdictPorts.Answer true)|RadixLoadRules.Banks=>Next(RadixScatterNext.Out true)
 |RadixLoadRules.Own c=>Load c end.
Definition load_table:=RadixLoadRules.table (Drive RadixDriveRules.Stop)(Drive RadixDriveRules.More)
 (BuildDir RadixGatherDirectoryPorts.Mark)(BuildDir RadixGatherDirectoryPorts.Number)(BuildDir RadixGatherDirectoryPorts.Finish)
 (Init RadixGatherSeedPorts.Boot)(Drive RadixDriveRules.Loop)(Verdict RadixVerdictPorts.Erase)(Next RadixScatterNext.Build)
 (sort RadixPorts.Iterate)(Lookup RadixReplyPorts.Open)(Lookup RadixReplyPorts.Next)(Lookup RadixReplyPorts.ToSort)
 (Verdict RadixVerdictPorts.Connect)(Verdict RadixVerdictPorts.Park) Load.
Definition load_row p n:=match load_source p with Some x=>load_table x n|None=>None end.
Definition table(p n:symbol):option(graph symbol nat):= match p,n with
 |_,Load c=>load_row p c
 |_,Drive c=>drive_row p c
 |_,Verdict _|Verdict _,_=>lookup_row verdict as_verdict RadixVerdictPorts.table p n
 |_,BuildDir _|BuildDir _,_=>lookup_row directory as_directory RadixGatherDirectoryPorts.table p n
 |Adj a,Adj b=>option_map(place Adj)(RadixAdjacentPorts.table a b)
 |Init _,_|_,Init _=>lookup_row init as_init RadixGatherSeedPorts.table p n
 |Next _,_|_,Next _=>fallback (lookup_row next as_rank RadixScatterNext.table p n) (lookup_row next as_next_sort RadixScatterNext.table p n)
 |_,_=>lookup_row gather as_gather RadixReplyPorts.table p n end.
Lemma sort_decodes s:as_sort(RadixAdjacentPorts.sort_label s)=Some s.
Proof. destruct s;reflexivity. Qed.
Lemma sort_faithful a q:as_sort a=Some q -> RadixAdjacentPorts.sort_label q=a.
Proof. destruct a;try discriminate;try destruct s;repeat match goal with b:bool|-_=>destruct b end;intros E;try discriminate;inversion E;reflexivity. Qed.
Lemma gather_decodes s:as_gather(gather s)=Some s.
Proof. destruct s;cbn [gather as_gather sort];rewrite ?sort_decodes;reflexivity. Qed.
Lemma gather_faithful s q:as_gather s=Some q->gather q=s.
Proof. destruct s;cbn [as_gather];try (intro E;inversion E;reflexivity);try discriminate.
 destruct(as_sort s) eqn:E;intro H;inversion H;unfold gather,sort;f_equal;eapply sort_faithful;exact E. Qed.
Lemma rank_faithful s q:as_rank s=Some q->next q=s.
Proof. destruct s;try destruct s;intros H;try discriminate;inversion H;reflexivity. Qed.
Lemma sort_next_faithful s q:as_next_sort s=Some q->next q=s.
Proof. destruct s;cbn [as_next_sort];try (intro E;inversion E;reflexivity);try discriminate.
 destruct(as_sort s)eqn:E;intro H;inversion H;unfold next,sort;f_equal;eapply sort_faithful;exact E. Qed.
Lemma sort_arity s:RadixAdjacentPorts.arity(RadixAdjacentPorts.sort_label s)=RadixPorts.aux s.
Proof. destruct s;reflexivity. Qed.
Lemma gather_positive s:positive(gather s)=RadixReplyPorts.positive s.
Proof. destruct s;try reflexivity;apply RadixDensePorts.sort_polar. Qed.
Lemma gather_arity s:arity(gather s)=RadixReplyPorts.aux s.
Proof. destruct s;try reflexivity;apply sort_arity. Qed.
Lemma next_positive s:positive(next s)=RadixScatterNext.positive s.
Proof. destruct s;try reflexivity;apply RadixDensePorts.sort_polar. Qed.
Lemma next_arity s:arity(next s)=RadixScatterNext.aux s.
Proof. destruct s;try reflexivity;apply sort_arity. Qed.
Lemma adjacent_table p n:table(Adj p)(Adj n)=option_map(place Adj)(RadixAdjacentPorts.table p n).
Proof. reflexivity. Qed.
Lemma sort_table p n:table(sort p)(sort n)=option_map(place sort)(RadixPorts.table p n).
Proof. destruct p,n;repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Lemma gather_table p n:table(gather p)(gather n)=option_map(place gather)(RadixReplyPorts.table p n).
Proof.
 destruct p as [p|p|p],n as [n|n|n].
 1: destruct p,n;repeat match goal with b:bool|-_=>destruct b end;reflexivity.
 all: unfold gather,sort;unfold table,lookup_row;cbn [as_gather];rewrite ?sort_decodes;reflexivity.
Qed.
(** Rank and sort share their physical bit constructors. Each rule actually
    used by the dispatcher has the same right side after this identification. *)
Lemma next_hit p n g:RadixScatterNext.table p n=Some g->table(next p)(next n)=Some(place next g).
Proof.
 destruct p as [p|p|p],n as [n|n|n];destruct p,n;try discriminate;
 repeat match goal with m:RadixRankPorts.mode|-_=>destruct m|k:RadixRankPorts.frame|-_=>destruct k|b:bool|-_=>destruct b end;intro E;try discriminate;inversion E;reflexivity.
Qed.
Lemma init_positive s:positive(init s)=RadixGatherSeedPorts.positive s. Proof. destruct s;reflexivity. Qed.
Lemma init_arity s:arity(init s)=RadixGatherSeedPorts.aux s. Proof. destruct s;reflexivity. Qed.
Lemma init_faithful s q:as_init s=Some q->init q=s.
Proof. destruct s;try destruct s;intros E;try discriminate;inversion E;reflexivity. Qed.
Lemma init_table p n:table(init p)(init n)=option_map(place init)(RadixGatherSeedPorts.table p n).
Proof. destruct p as [p|p],n as [n|n];try reflexivity.
 destruct p,n;repeat match goal with d:RadixRankPorts.mode|-_=>destruct d|k:RadixRankPorts.frame|-_=>destruct k|b:bool|-_=>destruct b end;reflexivity. Qed.
Lemma seed_rank_table p n:table(seed_rank p)(seed_rank n)=option_map(place seed_rank)(RadixRankPorts.table p n).
Proof. destruct p,n;repeat match goal with d:RadixRankPorts.mode|-_=>destruct d|k:RadixRankPorts.frame|-_=>destruct k|b:bool|-_=>destruct b end;reflexivity. Qed.
Lemma directory_positive s:positive(directory s)=RadixGatherDirectoryPorts.positive s.
Proof. destruct s;try destruct x;reflexivity. Qed.
Lemma directory_arity s:arity(directory s)=RadixGatherDirectoryPorts.aux s.
Proof. destruct s;try destruct x;reflexivity. Qed.
Lemma directory_faithful s q:as_directory s=Some q->directory q=s.
Proof. destruct s;try destruct s;intros E;try discriminate;inversion E;reflexivity. Qed.
Lemma directory_hit p n g:RadixGatherDirectoryPorts.table p n=Some g->table(directory p)(directory n)=Some(place directory g).
Proof.
 destruct p as [p|p|p],n as [n|n|n];destruct p,n;try discriminate;
 repeat match goal with d:RadixRankPorts.mode|-_=>destruct d|k:RadixRankPorts.frame|-_=>destruct k|b:bool|-_=>destruct b end;
 intros E;try discriminate;inversion E;reflexivity.
Qed.
Lemma verdict_positive s:positive(verdict s)=RadixVerdictPorts.positive s.
Proof. destruct s;[apply RadixDensePorts.sort_polar|reflexivity]. Qed.
Lemma verdict_arity s:arity(verdict s)=RadixVerdictPorts.arity s.
Proof. destruct s;[apply sort_arity|reflexivity]. Qed.
Lemma verdict_faithful s q:as_verdict s=Some q->verdict q=s.
Proof. destruct s;cbn [as_verdict];try (intro E;inversion E;reflexivity);try discriminate.
 destruct(as_sort s)eqn:E;intro H;inversion H;unfold verdict,sort;f_equal;eapply sort_faithful;exact E. Qed.
Lemma verdict_hit p n g:RadixVerdictPorts.table p n=Some g->table(verdict p)(verdict n)=Some(place verdict g).
Proof. destruct p as [p|p],n as [n|n];destruct p,n;try discriminate;repeat match goal with b:bool|-_=>destruct b end;intros E;try discriminate;inversion E;reflexivity. Qed.
Definition good p n rhs := positive p=true /\ positive n=false /\
 Permutation.Permutation (free_names rhs)(seq 0 (arity p+arity n)) /\ bound_linear rhs /\ graph_arity arity rhs=true /\ size rhs<=7.
Lemma lifted {L:Set} (i:L->symbol)(pol:L->bool)(ar:L->nat)(src:L->L->option(graph@{Set Set Set Set} L nat)) bound
 (P:forall s,positive(i s)=pol s)(Q:forall s,arity(i s)=ar s) (sig:rules_well_formed pol ar src bound) :
 bound<=7 -> forall x y g,option_map(place i)(src x y)=Some g -> good(i x)(i y)g.
Proof.
 intros Cap x y g E;pose proof (@inherit L symbol i pol positive ar arity src bound x y g P Q sig E) as C.
 unfold intact in C;destruct C as [D [F [H [W U]]]];unfold good;repeat split;try assumption.
 destruct(src x y) as [r|]eqn:R;try discriminate;inversion E;rewrite regraph_size;destruct(sig _ _ _ R)as [_ [_ [_ [_ [_ Z]]]]];lia.
Qed.
Lemma selection {L:Set}(i:L->symbol)(view:symbol->option L)(src:L->L->option(graph@{Set Set Set Set} L nat)):
 (forall s x,view s=Some x->i x=s) -> (forall x y g,option_map(place i)(src x y)=Some g->good(i x)(i y)g) ->
 forall p n g,lookup_row i view src p n=Some g->good p n g.
Proof.
 intros Back OK p n g;unfold lookup_row;destruct(view p)eqn:X,(view n)eqn:Y;try discriminate;intros R.
 rewrite <- (Back _ _ X),<-(Back _ _ Y);now apply OK.
Qed.
Definition drive_check p n:=match drive_table p n with None=>true|Some g=>
 positive(drive_symbol p) && negb(positive(Drive n)) &&
 conserved(free_names g)(seq 0 (arity(drive_symbol p)+arity(Drive n))) &&
 bound_ok g && graph_arity arity g && (size g<=?7) end.
Lemma drive_checked p n:drive_check p n=true.
Proof. destruct p,n;try destruct c;repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Lemma drive_faithful p c:drive_source p=Some c->drive_symbol c=p.
Proof. destruct p;try destruct s;try destruct s;try destruct c0;try destruct c1;
 repeat match goal with b:bool|-_=>destruct b end;intros E;try discriminate;inversion E;reflexivity. Qed.
Lemma drive_good p n g:drive_row p n=Some g->good p (Drive n) g.
Proof. unfold drive_row;destruct(drive_source p)eqn:S;try discriminate;intro E;rewrite <-(drive_faithful p S).
 pose proof(drive_checked s n)as H;unfold drive_check in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P N] F] B] A] L];unfold good;repeat split;auto using conservation,internal_ok.
Qed.
Definition load_check p n:=match load_table p n with None=>true|Some g=>
 positive(load_symbol p) && negb(positive(Load n)) &&
 conserved(free_names g)(seq 0 (arity(load_symbol p)+arity(Load n))) &&
 bound_ok g && graph_arity arity g && (size g<=?7) end.
Lemma load_checked p n:load_check p n=true.
Proof. destruct p,n;try destruct c;reflexivity. Qed.
Lemma load_good p n g:load_row p n=Some g->good p (Load n) g.
Proof. unfold load_row;destruct(load_source p)as [s|]eqn:S;try discriminate;intro E.
 assert(B:load_symbol s=p)by(destruct p;try destruct c;repeat match goal with b:bool|-_=>destruct b end;inversion S;reflexivity).
 rewrite <-B;pose proof(load_checked s n)as H;unfold load_check in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P N] F] L] A] K];unfold good;repeat split;auto using conservation,internal_ok.
Qed.
Theorem signature : rules_well_formed positive arity table 7.
Proof.
 assert(Gather:forall p n g,lookup_row gather as_gather RadixReplyPorts.table p n=Some g->good p n g).
 { apply selection;[exact gather_faithful|eapply lifted;[apply gather_positive|apply gather_arity|apply RadixReplyPorts.signature|lia]]. }
 assert(Rank:forall p n g,lookup_row next as_rank RadixScatterNext.table p n=Some g->good p n g).
 { apply selection;[exact rank_faithful|eapply lifted;[apply next_positive|apply next_arity|apply RadixScatterNext.signature|lia]]. }
 assert(Sort:forall p n g,lookup_row next as_next_sort RadixScatterNext.table p n=Some g->good p n g).
 { apply selection;[exact sort_next_faithful|eapply lifted;[apply next_positive|apply next_arity|apply RadixScatterNext.signature|lia]]. }
 assert(Seed:forall p n g,lookup_row init as_init RadixGatherSeedPorts.table p n=Some g->good p n g).
 { apply selection;[exact init_faithful|eapply lifted;[apply init_positive|apply init_arity|apply RadixGatherSeedPorts.signature|lia]]. }
 assert(Dir:forall p n g,lookup_row directory as_directory RadixGatherDirectoryPorts.table p n=Some g->good p n g).
 { apply selection;[exact directory_faithful|eapply lifted;[apply directory_positive|apply directory_arity|apply RadixGatherDirectoryPorts.signature|lia]]. }
 assert(Ver:forall p n g,lookup_row verdict as_verdict RadixVerdictPorts.table p n=Some g->good p n g).
 { apply selection;[exact verdict_faithful|eapply lifted;[apply verdict_positive|apply verdict_arity|apply RadixVerdictPorts.signature|lia]]. }
 assert(Both:forall p n g,fallback (lookup_row next as_rank RadixScatterNext.table p n) (lookup_row next as_next_sort RadixScatterNext.table p n)=Some g->good p n g).
 { intros p n g;destruct(lookup_row next as_rank RadixScatterNext.table p n)eqn:E;[intro H;inversion H;subst;now apply Rank|apply Sort]. }
 intros p n g;change (table p n=Some g->good p n g);destruct p,n;
 first [exact (@load_good _ _ _)|exact (@drive_good _ _ _)|exact (Ver _ _ _)|exact (Dir _ _ _)|exact (Seed _ _ _)|exact (Both _ _ _)|exact (Gather _ _ _)|eapply (@lifted _ Adj RadixAdjacentPorts.positive RadixAdjacentPorts.arity RadixAdjacentPorts.table 4 (fun _=>eq_refl) (fun _=>eq_refl) RadixAdjacentPorts.signature);lia].
Qed.
Print Assumptions signature.
