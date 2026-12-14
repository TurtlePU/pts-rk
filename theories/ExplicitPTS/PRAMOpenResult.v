From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals Streaming PRAMNames PRAMInline PRAMInlineProgram PRAMRows PRAMScan PRAMProgram PRAMState
 PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix PRAMRagged PRAMProbeLevels PRAMRetain PRAMExpand PRAMOpenOwners PRAMOpenEmit.
Import ListNotations.

Lemma emission_keep cap s q:(q<244 \/247<q)->forall i,semantics (emission cap) s q i=s q i.
Proof. intros P;apply (PRAMRetain.outside 244 247);auto;unfold interval,emission;repeat constructor;cbn [target atrow port];lia. Qed.
Lemma result_value q cap s r:r<q->let a:=before (s 218) r in let n:=s 217 r in
 s 218 r=a+n->a+n<=cap->let good:=fun k=>s 247 (a+k)=?s 230 (a+k) in
 let ell:=before (s 239) (a+n)-before (s 239) a in
 semantics (result q cap) s 249 r=Nat.b2n (((s 233 r<=?n) && (ell=?n)) && forallb good (seq 0 n)).
Proof.
 intros R a n End Room good ell;set (c:=step (atrow cap 248 (eq (eq (cell 247) (cell 230)) (lit 0))) s).
 set (d:=step (summed cap 248) c);set (bad:=fun i=>if s 247 i=?s 230 i then 0 else 1).
 assert (Bank:forall i,d 248 i=scanned cap bad i).
 { intros i;change (padded cap (fun j=>prefix (c 248) (S j)) i=scanned cap bad i);unfold scanned,padded;destruct (_<?_) eqn:I;auto.
   apply Nat.ltb_lt in I;apply prefix_agrees;intros j J;unfold c;rewrite at_self by lia;cbn [eq value cell lit calculate];
   unfold bad;destruct (s 247 j=?s 230 j),(Nat.ltb_spec j cap);try lia;reflexivity. }
 assert (Keep:forall p,p<>248->forall i,d p i=s p i).
 { intros p P i;unfold d;cbv beta iota zeta delta [step assign];rewrite (proj2 (Nat.eqb_neq 248 p) ltac:(lia));unfold c;apply at_other;lia. }
 assert (Pre:forall p,p<>248->forall k,before (d p) k=before (s p) k) by (intros;apply before_equal;auto).
 unfold result;cbn [semantics];fold c d;rewrite at_self by exact R;unfold displacement;cbn [mul eq sub value cell lit calculate];
 rewrite le_word,!start_value;cbn [value cell];rewrite !Keep,(Pre 218),(Pre 239) by lia;fold a n;rewrite End;
 rewrite (Pre 239 ltac:(lia) a) by lia;fold ell.
 rewrite (before_equal (d 248) (scanned cap bad) (a+n)) by auto;
 rewrite (before_equal (d 248) (scanned cap bad) a) by auto;rewrite relative_prefix by exact Room.
 assert (Bad:prefix (fun j=>bad (a+j)) n=prefix (indicator_zero good) n) by (apply prefix_agrees;intros k K;unfold bad,indicator_zero,good;reflexivity).
 rewrite Bad;assert (Same:(prefix (indicator_zero good) n=?0)=forallb good (seq 0 n)) by
   (apply Bool.eq_true_iff_eq;rewrite Nat.eqb_eq,bad_sum_zero,all_bits;tauto).
 rewrite Same;destruct (s 233 r<=?n),(ell=?n),(forallb good (seq 0 n));reflexivity.
Qed.
Lemma same_all {A} (f g:A->bool) xs:(forall i,In i xs->f i=g i)->forallb f xs=forallb g xs.
Proof. induction xs;intro E;[reflexivity|cbn [forallb];rewrite E,IHxs by (auto with datatypes);reflexivity]. Qed.
Definition open_program q cap:=owner_steps cap++emission cap++result q cap.
Lemma open_row q cap s r target arg body:
 r<q->let a:=before (s 218) r in let n:=length target in s 218 r=a+n->a+n<=cap->
 inputs s r a target arg body->semantics (open_program q cap) s 249 r=Nat.b2n (generated_eq arg body target).
Proof.
 intros R a n End Room In;pose proof In as Same;destruct In as [Target [B [Arg [Lane [Patt Read]]]]].
 set (p:=semantics (owner_steps cap) s);set (u:=semantics (emission cap) p).
 destruct (open_owner_state cap s) as [Widths [Owners Keep]];fold p in Widths,Owners,Keep.
 assert (Old:forall port,port<239->forall i,u port i=s port i) by
   (intros;unfold u;rewrite emission_keep,Keep by lia;reflexivity).
 assert (Start:before (u 218) r=a) by (destruct r;[reflexivity|cbn [before];rewrite Old by lia;reflexivity]).
 unfold open_program;rewrite !semantics_cat;fold p u.
 pose proof (result_value q cap u r R) as Result;rewrite Start,(Old 217),Target,(Old 218) in Result by lia;fold n in Result;
 specialize (Result End Room);cbv zeta in Result;rewrite Result,(Old 233),B by lia.
 unfold generated_eq;fold n;destruct (Nat.leb_spec (length body) n) as [Fits|TooLong];[|reflexivity].
 assert (Sum:forall k,k<=n->before (u 239) (a+k)-before (u 239) a=chunk s a k).
 { intros k K;assert (V:forall j,u 239 j=scanned cap (widths s) j) by (intro j;unfold u;rewrite emission_keep by lia;apply Widths).
   rewrite (before_equal (u 239) (scanned cap (widths s)) (a+k)) by auto;
   rewrite (before_equal (u 239) (scanned cap (widths s)) a) by auto;apply chunk_end;lia. }
 rewrite (Sum n ltac:(lia)),(prefix_width s r a target arg body Same Fits n ltac:(lia)),Nat.min_r by lia.
 destruct (Nat.eqb_spec (starts (length arg) body (length body)) n) as [Size|Size];[|reflexivity].
 cbn [andb];f_equal;apply same_all;intros j J;apply in_seq in J.
 assert (Cut:j<length (flat_map (expansion arg) body)) by (rewrite <-total_extent;lia).
 destruct (owner_in_chunk arg body j Cut) as [K [[Left Right] Output]];set (k:=find_body (length arg) body j) in *.
 destruct (Lane j ltac:(lia)) as [Row [Off Expected]].
 assert (Bounds:chunk s a k<=j<chunk s a (S k)).
 { rewrite !(prefix_width s r a target arg body Same Fits) by lia;rewrite !Nat.min_l by lia;auto. }
 destruct (Owners r j k a eq_refl Row Off ltac:(lia) ltac:(lia) Bounds) as [Hit Id];
 rewrite (prefix_width s r a target arg body Same Fits) in Id by lia;rewrite Nat.min_l in Id by lia.
 destruct (Patt k K ltac:(lia)) as [Word Dep];rewrite (Old 230),Expected by lia;f_equal;unfold u;
 eapply (emission_value cap p (a+j) r (a+k) (j-starts (length arg) body k) body k arg j);
 auto;try lia;try solve [rewrite Keep by lia;auto].
 intros h Hole;rewrite !Keep by lia;apply Read;rewrite starts_prefix in Right,Left by lia;
 rewrite starts_prefix by lia;cbn [prefix] in Right;unfold widths_by_size at 2 in Right;rewrite Hole in Right;lia.
Qed.
