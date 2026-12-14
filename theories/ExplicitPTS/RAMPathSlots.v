From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors
 CompactMachine CompactScope CompactRecords RecordRequests RecordDecision FileClass FileBindings PRAMFile PRAMPaths
 RequestLayout RawIntervals RAMPathSteps RAMPathCoverage RAMPathDecision.
Import ListNotations.
Definition lower (mode:bool):=if mode then 2 else 0.
Definition upper mode xs:=if mode:bool then ends xs 2 else length xs.
Definition slot_gate xs pass (r:option demand):=match r with Some (path_test p q)=>path_steps xs pass p q|_=>true end.
Lemma ordinary_path xs k i p q:ordinary xs k i=Some (path_test p q)->
 tag_at xs (i/4)=Some eCast /\p=child xs (i/4) 2 /\q=child xs (i/4) 3.
Proof. unfold ordinary;intro Row;apply nth_error_In in Row;exact (path_request _ _ _ _ _ Row). Qed.
Lemma row_placement mode xs k h b sp i p q:physical_tree xs->
 row mode xs k h b sp i=Some (path_test p q)->exists l u,RAMPlacement.placed xs p (trail_node l) /\RAMPlacement.placed xs q (trail_node u).
Proof.
 intros Tree R;unfold row in R.
 assert (Ord:ordinary xs k i=Some (path_test p q)).
 { destruct mode;auto;destruct (_<?_) in R;[destruct (_&&_) in R;congruence|].
   destruct (_<?_) in R;[destruct (_<?_) in R|];discriminate. }
 destruct (ordinary_path _ _ _ _ _ Ord) as [Tag [-> ->]];apply actual_trails;assumption.
Qed.
Lemma cast_slot mode xs k h b sp p:lower mode<=p<upper mode xs->p<length xs->tag_at xs p=Some eCast->
 let i:=3+p*4 in i<lanes mode (length xs) /\
 row mode xs k h b sp i=Some (path_test (child xs p 2) (child xs p 3)).
Proof.
 intros Range P T i;assert (Div:i/4=p) by (unfold i;rewrite Nat.div_add by lia;cbn;lia).
 assert (Mod:i mod 4=3) by (unfold i;rewrite Nat.Div0.mod_add by lia;reflexivity).
 assert (Ord:ordinary xs k i=Some (path_test (child xs p 2) (child xs p 3))) by (unfold ordinary;rewrite Div,Mod;unfold at_node;now rewrite T).
 destruct mode;cbn [lanes lower upper] in *;unfold row;split;try (unfold i;lia);auto.
 rewrite (proj2 (Nat.ltb_lt i (4*length xs)) ltac:(unfold i;lia)),Div,(proj2 (Nat.leb_le 2 p) ltac:(lia)),(proj2 (Nat.ltb_lt p (ends xs 2)) ltac:(lia));exact Ord.
Qed.
Lemma span_nodes xs p x:RAMPlacement.placed xs p x->span_at xs p=nodes x.
Proof. intro X;unfold span_at;rewrite (located_end _ _ _ X);lia. Qed.
Lemma retained_paths mode xs k h b sp pass weak:physical_tree xs->
 (upper mode xs<=length xs)->
 (forallb pass (seq 0 (length xs))=true <->cast_checks xs pass (lower mode) (upper mode xs))->
 let rows:=row mode xs k h b sp in let q:=lanes mode (length xs) in
 (forall i,i<q->weak i && slot_gate xs pass (rows i)=true)<->
 (forall i,i<q->weak i=true) /\forallb pass (seq 0 (length xs))=true.
Proof.
 intros Tree Bound Coverage rows q;split.
 - intro All;split;[intros i I;specialize (All i I);apply andb_true_iff in All as [W _];exact W|apply Coverage].
   intros p Range T j l J X;destruct (cast_slot mode xs k h b sp p Range ltac:(lia) T) as [I R].
   specialize (All _ I);fold rows in R;rewrite R in All;apply andb_true_iff in All as [_ G].
   cbn [slot_gate] in G;unfold path_steps in G;apply andb_true_iff in G as [L U];apply every_seq;rewrite <-(span_nodes _ _ _ X).
   destruct J as [J|J];subst j;assumption.
 - intros [Weak All] i I;rewrite (Weak i I);cbn [andb].
   destruct (rows i) as [[p|p o fo|u v|p v|]|] eqn:R;try reflexivity.
   destruct (row_placement _ _ _ _ _ _ _ _ _ Tree R) as [l [r [X Y]]];apply andb_true_iff;split;apply forallb_forall;intros j In;
     apply in_seq in In;rewrite <-every_seq in All;apply All.
   + rewrite (span_nodes _ _ _ X) in In;pose proof (located_size _ _ _ X);lia.
   + rewrite (span_nodes _ _ _ Y) in In;pose proof (located_size _ _ _ Y);lia.
Qed.
Lemma cast_shape xs p:physical_tree xs->tag_at xs p=Some eCast->
 exists a b l u,RAMPlacement.placed xs p (quaternary eCast a b (trail_node l) (trail_node u)).
Proof.
 intros [root [H [P N]]] T;assert (I:p<length xs) by (apply nth_error_Some;unfold tag_at in T;intro Z;rewrite Z in T;discriminate).
 destruct (all_nodes xs root 0 H P p ltac:(lia)) as [x [X Form]];pose proof (known_tag _ _ _ X) as Tag;rewrite T in Tag.
 destruct x;cbn [top] in Tag;injection Tag as <-;cbn [shape Framing.layout snd] in Form;
 repeat match goal with W:_ /\ _ |- _=>destruct W end;try discriminate.
 match goal with W:[_;_;_;_]=[_;_;_;_] |- _=>injection W as A B C D;
 destruct (trail_inverse x3 ltac:(assumption) ltac:(symmetry;exact C)) as [l ->];
 destruct (trail_inverse x4 ltac:(assumption) ltac:(symmetry;exact D)) as [u ->] end.
 eauto 6.
Qed.
Lemma path_geometry mode xs k h b sp i p q s:physical_tree xs->(forall a,s 2 a=ends xs a)->
 (mode=true->exists c,RAMPlacement.placed xs 2 (proof_node c))->row mode xs k h b sp i=Some (path_test p q)->
 exists l u,RAMPlacement.placed xs p (trail_node l) /\RAMPlacement.placed xs q (trail_node u) /\
 covered (window mode s) p (nodes (trail_node l)) /\covered (window mode s) q (nodes (trail_node u)).
Proof.
 intros Tree End Root R.
 assert (Facts:ordinary xs k i=Some (path_test p q) /\(mode=true->2<=i/4<ends xs 2)).
 { unfold row in R;destruct mode;[|split;[exact R|discriminate]];destruct (_<?_) in R.
   - destruct ((2<=?i/4)&&(i/4<?ends xs 2)) eqn:K;[|discriminate];split;[exact R|].
     apply andb_true_iff in K as [B C];apply Nat.leb_le in B;apply Nat.ltb_lt in C;auto.
   - destruct (_<?_) in R;[destruct (_<?_) in R|];discriminate. }
 destruct Facts as [Ord Range];destruct (ordinary_path _ _ _ _ _ Ord) as [T [-> ->]].
 destruct (cast_shape xs _ Tree T) as (a&b0&l&u&X);exists l,u;split;[eapply (located_child _ _ _ 2 _ X);reflexivity|];
 split;[eapply (located_child _ _ _ 3 _ X);reflexivity|].
 destruct mode;[|split;intros j J;reflexivity];destruct (Root eq_refl) as [c P].
 split;intros j J;unfold window;rewrite End;
 first [exact (proof_window xs c _ _ 2 l P (Range eq_refl) X eq_refl j J)|
 exact (proof_window xs c _ _ 3 u P (Range eq_refl) X eq_refl j J)].
Qed.
