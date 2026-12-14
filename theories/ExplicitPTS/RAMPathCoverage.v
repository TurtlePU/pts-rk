From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors
 CompactMachine CompactScope CompactRecords RecordRequests RecordDecision FileDecision FileCosts ClosedTarget
 RawIntervals PRAMStepCells RAMPathSteps RankLayout.
Import ListNotations.
Lemma every_seq f p n:every f p n <->forallb f (seq p n)=true.
Proof. unfold every;rewrite forallb_forall;split;intros A i I;apply A;now apply in_seq. Qed.
Lemma child_range xs x p j y:placed xs p x->nth_error (children_of x) j=Some y->
 p<=child xs p j /\child xs p j+nodes y<=p+nodes x.
Proof.
 intros P J;assert (K:j<length (children_of x)) by (apply nth_error_Some;congruence).
 rewrite (physical_child xs p x j P K);destruct x;destruct j as [|[|[|[|j]]]];cbn [children_of length] in K;try lia;
 cbn [children_of nth_error] in J;injection J as <-;cbn [position children_of starts nth nodes];lia.
Qed.
Definition cast_checks xs pass lo hi:=forall p,lo<=p<hi->tag_at xs p=Some eCast->
 forall j l,(j=2 \/j=3)->placed xs (child xs p j) (trail_node l)->every pass (child xs p j) (nodes (trail_node l)).
Lemma all_trails xs pass lo hi:every pass 0 (length xs)->cast_checks xs pass lo hi.
Proof. intros All p P T j l J X r R;pose proof (located_size _ _ _ X);apply All;lia. Qed.
Lemma raw_checked xs pass:quiet_rows xs pass->forall p t,placed xs p (raw_node t)->every pass p (nodes (raw_node t)).
Proof. intros Q p t X;apply every_seq;rewrite raw_length;apply raw_rows with (xs:=xs);assumption. Qed.
Section ProofNodes.
Variable xs:list record.
Variable pass:nat->bool.
Variables lo hi:nat.
Hypothesis Quiet:quiet_rows xs pass.
Hypothesis Checks:cast_checks xs pass lo hi.
Lemma proof_range c:forall p,placed xs p (proof_node c)->lo<=p->p+nodes (proof_node c)<=hi->
 every pass p (nodes (proof_node c)).
Proof.
 induction c;intros p P Lower Upper;match type of P with placed _ _ ?x=>pose proof (nonempty_size x) as Non end;apply (proj2 (join_check xs pass p _ P));split.
 all: try solve [apply Quiet;[pose proof (located_size _ _ _ P);lia|
    rewrite (known_op _ _ _ (known_tag _ _ _ P));cbn [proof_node top];try destruct name;discriminate]].
 all: intros j y J;pose proof (child_range _ _ _ _ _ P J) as Lim;pose proof (located_child _ _ _ _ _ P J) as Y.
 all: unfold field_checked;destruct j as [|[|[|[|j]]]];cbn [proof_node children_of nth_error] in J;
   try solve [destruct name;discriminate];try discriminate;try (destruct j;discriminate);injection J as <-.
 all: first [apply raw_checked with (xs:=xs);assumption|match goal with H:forall q,placed xs q (proof_node ?c)->_ |- every pass _ (nodes (proof_node ?c))=>apply H;[exact Y|lia|lia] end|
  apply (Checks p ltac:(lia) (known_tag _ _ _ P));[auto|exact Y]].
Qed.
Lemma file_range f:forall p,placed xs p (library_node f)->lo<=p->p+nodes (library_node f)<=hi->
 every pass p (nodes (library_node f)).
Proof.
 induction f;intros p P A B;match type of P with placed _ _ ?x=>pose proof (nonempty_size x) as Non end;apply (proj2 (join_check xs pass p _ P));split;
 try solve [apply Quiet;[pose proof (located_size _ _ _ P);lia|
 rewrite (known_op _ _ _ (known_tag _ _ _ P));discriminate]].
 all: intros j y J;pose proof (child_range _ _ _ _ _ P J) as Lim;pose proof (located_child _ _ _ _ _ P J) as Y.
 all: unfold field_checked;destruct j as [|[|[|j]]];cbn [library_node children_of nth_error] in J;try discriminate;try (destruct j;discriminate);injection J as <-.
 all: first [apply IHf;[exact Y|lia|lia]|apply proof_range;[exact Y|lia|lia]|apply raw_checked with (xs:=xs);assumption].
Qed.
End ProofNodes.
Theorem file_coverage xs pass f:CompactRecords.represents xs f->quiet_rows xs pass->
 (forallb pass (seq 0 (length xs))=true <->cast_checks xs pass 0 (length xs)).
Proof.
 intros Rep Quiet;rewrite <-every_seq;split;[apply all_trails|intro C].
 apply file_offsets in Rep;assert (P:placed xs 0 (library_node f)) by (rewrite Rep;now exists []).
 assert (N:nodes (library_node f)=length xs) by (rewrite Rep,emitted_size;cbn;lia).
 rewrite <-N;apply (file_range xs pass 0 (length xs) Quiet C f 0 P);lia.
Qed.
Theorem tree_coverage xs pass c:placed xs 2 (proof_node c)->quiet_rows xs pass->
 (forall i,i<length xs->(i<2 \/ends xs 2<=i)->pass i=true)->
 (forallb pass (seq 0 (length xs))=true <->cast_checks xs pass 2 (ends xs 2)).
Proof.
 intros P Quiet Idle;rewrite <-every_seq;split;[apply all_trails|intro C].
 pose proof (located_end _ _ _ P) as Cut;
 pose proof (proof_range xs pass 2 (ends xs 2) Quiet C c 2 P ltac:(lia) ltac:(lia)) as Inside.
 intros i I;destruct (Nat.lt_ge_cases i 2), (Nat.lt_ge_cases i (ends xs 2));try (apply Idle;lia);apply Inside;lia.
Qed.
Lemma nested_end xs x:forall p hi,placed xs p x->p+nodes x<=hi->every (fun i=>ends xs i<=?hi) p (nodes x).
Proof.
 induction x;intros p hi P B;apply (proj2 (join_check xs _ p _ P));split;try solve [apply Nat.leb_le;now rewrite (located_end _ _ _ P)].
 all: intros j y J;pose proof (child_range _ _ _ _ _ P J) as Lim;pose proof (located_child _ _ _ _ _ P J) as Y.
 all: unfold field_checked;destruct j as [|[|[|[|j]]]];cbn [children_of nth_error] in J;try discriminate;try (destruct j;discriminate);injection J as <-.
 all: match goal with H:forall p hi,placed _ p ?x ->_ |-every _ _ (nodes ?x)=>apply H;[exact Y|lia] end.
Qed.
Lemma subtree_end xs x p i:placed xs p x->p<=i<p+nodes x->ends xs i<=p+nodes x.
Proof. intros P I;apply Nat.leb_le;apply (nested_end xs x p (p+nodes x) P (Nat.le_refl _) i I). Qed.
Lemma proof_window xs c p x j l:placed xs 2 (proof_node c)->2<=p<ends xs 2->placed xs p x->
 nth_error (children_of x) j=Some (trail_node l)->covered (fun i=>(2<=?i)&&(i<?ends xs 2)) (child xs p j) (nodes (trail_node l)).
Proof.
 intros Root P Cast J i I;pose proof (located_end _ _ _ Root) as Cut;pose proof (subtree_end _ _ _ p Root ltac:(lia)) as Limit;
 pose proof (located_end _ _ _ Cast) as E;pose proof (child_range _ _ _ _ _ Cast J) as Sub;apply andb_true_iff;split;[apply Nat.leb_le|apply Nat.ltb_lt];lia.
Qed.
