From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMCode RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMScopeFields
 ClosedTarget CompactMachine CompactScope CompactRecords RecordRequests RecordDecision FileDecision TreeEncoding TreeFramed TreeScopeInput TreeSpine.
Import ListNotations.

Definition local xs base p:=match tag_at xs p with None=>false|Some t=>local_check 0 (base+current_h xs p) t end.
Lemma at_tag xs base p x:placed xs p x ->local xs base p=local_check 0 (base+current_h xs p) (top x).
Proof. intro X;unfold local;now rewrite (known_tag _ _ _ X). Qed.
Lemma child_depth xs p x i:framed_region xs->shape x->placed xs p x->i<length (children_of x)->
 current_h xs (child xs p i)=next_h (current_h xs p) (top x) i.
Proof. intros F S X I;rewrite (physical_child _ _ _ _ X I);apply (proj2 (field_levels xs p x 0 F S X i I)). Qed.
Lemma shifted_raw xs base t:forall p,framed_region xs->placed xs p (CompactRecords.raw_node t)->
 (every (local xs base) p (nodes (CompactRecords.raw_node t)) <-> scoped_tree 0 (base+current_h xs p) t=true).
Proof.
 induction t;intros p F X;try destruct o;
 try solve [rewrite leaf_check,(at_tag _ _ _ _ X);reflexivity].
 all: pose proof (child_depth xs p _ 0 F (proj2 (raw_form _)) X ltac:(cbn;lia)) as D0;
   pose proof (child_depth xs p _ 1 F (proj2 (raw_form _)) X ltac:(cbn;lia)) as D1;
   pose proof (located_child _ _ _ 0 (CompactRecords.raw_node t1) X eq_refl) as L;
   pose proof (located_child _ _ _ 1 (CompactRecords.raw_node t2) X eq_refl) as R;
   rewrite (two _ _ _ _ _ _ X),(at_tag _ _ _ _ X);
   unfold field_checked;rewrite (IHt1 _ F L),(IHt2 _ F R),D0,D1;
   cbn [CompactRecords.raw_node top scoped_tree under next_h increment local_check Nat.b2n Nat.eqb];rewrite ?Nat.add_0_r,?Nat.add_1_r,?Nat.add_succ_r,?andb_true_iff;try tauto.
 all: unfold next_h;cbn [increment Nat.eqb Nat.b2n];rewrite ?Nat.add_0_r,?Nat.add_1_r,?Nat.add_succ_r;tauto.
Qed.
Lemma no_globals xs p:live xs 0 p=local xs 0 p.
Proof. unfold live,local,tag_at,current_g;destruct (nth_error xs p) as [[[t|] e]|];reflexivity. Qed.
Definition cutoff xs:=ends xs 2.
Definition checked xs h p:=local xs (if p<?cutoff xs then 0 else h) p.
Definition flag xs h:=forallb (checked xs h) (seq 0 (length xs)).
Lemma equality_on b c p n:(forall i,p<=i<p+n->b i=c i)->(every b p n<->every c p n).
Proof. intro E;unfold every;split;intros H i I;specialize (H i I);specialize (E i I);congruence. Qed.
Lemma lexical_forward d:lexical_context d->Forall lexical_code (forward d).
Proof. induction d;cbn [forward lexical_context];[constructor|intros [A B];apply Forall_app;split;auto using Forall_nil,Forall_cons]. Qed.
Lemma lexical_nest ds e:Forall lexical_code ds->lexical_code e->lexical_code (nest ds e).
Proof. induction 1;intro E;cbn [nest lexical_code];auto. Qed.
Theorem tree_scope q:TreeFramed.lexical (Claim q)->
 let xs:=emit 0 (scratch q) [] in let h:=length (forward (declarations q)) in flag xs h=valid q.
Proof.
 intros [DL PL] xs h;set (c:=nest (forward (declarations q)) (RAMCode.proof q));set (t:=target q);set (u:=proof_node c).
 assert (W:placed xs 0 (scratch q)) by (now exists []).
 assert (S:shape (scratch q)) by apply (proj2 (file_form _)).
 assert (F:framed_region xs) by (apply every_record with (k:=Framing.library);apply framing_exact;exists (0+nodes (scratch q));apply (emit_parses _ S 0 [])).
 pose proof (located_child _ _ _ 1 u W eq_refl) as ProofAt;
 pose proof (located_child _ _ _ 2 (CompactRecords.raw_node t) W eq_refl) as TypeAt.
 pose proof (located_child _ _ _ 0 (RAMInput.leaf emptyFile) W eq_refl) as Empty.
 change (placed xs 1 (RAMInput.leaf emptyFile)) in Empty;assert (One:ends xs 1=2) by (apply (located_end _ _ _ Empty)).
 change (placed xs (ends xs 1) u) in ProofAt;rewrite One in ProofAt;
 change (placed xs (ends xs (ends xs 1)) (CompactRecords.raw_node t)) in TypeAt;rewrite One in TypeAt;fold (cutoff xs) in TypeAt.
 assert (End:cutoff xs=2+nodes u) by (apply (located_end _ _ _ ProofAt)).
 assert (Fresh0:current_h xs 0=0) by apply level_zero.
 pose proof (child_depth _ _ _ 1 F S W ltac:(cbn;lia)) as D1;pose proof (child_depth _ _ _ 2 F S W ltac:(cbn;lia)) as D2.
 change (current_h xs (ends xs 1)=current_h xs 0+0) in D1;change (current_h xs (ends xs (ends xs 1))=current_h xs 0+0) in D2;
 rewrite One,Fresh0 in D1,D2;fold (cutoff xs) in D2.
 assert (Lex:lexical_code c) by (apply lexical_nest;[apply lexical_forward|];assumption).
 assert (P:every (checked xs h) 2 (nodes u)<->scoped_code 0 0 c=true).
 { rewrite equality_on with (c:=live xs 0) by (intros i I;unfold checked;rewrite (proj2 (Nat.ltb_lt i (cutoff xs)) ltac:(lia));now rewrite no_globals).
   change (occupied xs 0 2 (nodes u)<->scoped_code 0 0 c=true);rewrite <-(scoped_physical xs 0 u 2 F (proj2 (proof_form c)) ProofAt),D1;unfold u;rewrite scope_code by exact Lex;reflexivity. }
 assert (T:every (checked xs h) (cutoff xs) (nodes (CompactRecords.raw_node t))<->scoped_tree 0 h t=true).
 { rewrite equality_on with (c:=local xs h) by (intros i I;unfold checked;now rewrite (proj2 (Nat.ltb_ge i (cutoff xs)) ltac:(lia))).
   rewrite (shifted_raw _ _ _ _ F TypeAt),D2,Nat.add_0_r;reflexivity. }
 assert (Len:length xs=2+nodes u+nodes (CompactRecords.raw_node t)) by
   (unfold xs;rewrite emitted_size;unfold scratch;cbn [library_node nodes length];fold c t u;lia).
 unfold flag,valid;fold h c t;apply eq_true_iff_eq;rewrite forallb_forall,andb_true_iff.
 assert (All:(forall i,In i (seq 0 (length xs))->checked xs h i=true)<->every (checked xs h) 0 (length xs))
   by (unfold every;split;intros H i I;apply H;[apply in_seq;lia|apply in_seq in I;lia]).
 rewrite All,<-P,<-T;assert (A:checked xs h 0=true) by (unfold checked;rewrite (at_tag _ _ _ _ W);reflexivity).
 assert (B:checked xs h 1=true) by (unfold checked;rewrite (at_tag _ _ _ _ Empty);reflexivity).
 unfold every;split;[intros H;split;intros;apply H;lia|intros [L R] i I;destruct i as [|[|i]];auto;destruct (Nat.lt_ge_cases (Datatypes.S (Datatypes.S i)) (cutoff xs));[apply L|apply R];lia].
Qed.
