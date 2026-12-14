From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget Streaming PRAMClosed PRAMNames PRAMTables PRAMClassifier
 PRAMInline PRAMInlineProgram PRAMOperands PRAMRectFirst PRAMRectExact PRAMViews PRAMChecks PRAMRagged PRAMPieces PRAMPattern PRAMRows
 PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix PRAMRetain PRAMOpenOwners PRAMOpenEmit PRAMOpenResult
 PRAMPackedOpen PRAMWords PRAMWordEval PRAMOrdinary PRAMDescriptors PRAMProbeLevels PRAMOrdinaryRows PRAMDispatch.
Import ListNotations.

Lemma plain_packing q cap s d:(d<218\/221<d<225\/228<d)->forall j,semantics (packed q cap) s d j=s d j.
Proof. intros P j;unfold packed;rewrite semantics_cat,(PRAMRetain.outside _ _ _ d (pieces_interval cap)) by lia;
 apply (proj2 (proj2 (pack_store q cap s)));lia. Qed.
Lemma open_setup_keeps q cap s d:(d<217\/235<d)->forall j,semantics (setup_open q cap) s d j=s d j.
Proof. intros P j;unfold setup_open;rewrite !semantics_cat,slots_kept,plain_packing,rows_inputs by lia;reflexivity. Qed.
Lemma start_beta q cap s r arg body t:r<q->s 320 r=3->s 321 r=4->prefix (width_at s) q<=cap->
 natural_formula s (s 324 r) (s 325 r) (s 326 r) t->
 width_word s (s 322 r)=length body->width_word s (s 323 r)=length arg->
 reads_at s (s 322 r/2) body->reads_at s (s 323 r/2) arg->
 let z:=semantics (setup_open q cap) s in let a:=prefix (width_at s) r in
 before (z 218) r=a /\z 218 r=a+ClosedTarget.size t /\a+ClosedTarget.size t<=cap /\inputs z r a (Intervals.prefix t) arg body.
Proof.
 intros R Kind App Room [Size Tar] BL AL RB RA z a;set (u:=semantics (prepare_rows q) s);set (v:=semantics (packed q cap) u).
 assert (Z:z=semantics (prepare_slots cap) v) by (unfold z,setup_open;now rewrite !semantics_cat).
 assert (Us:forall d,d<217\/235<d->forall j,u d j=s d j) by (intros;apply rows_inputs;assumption).
 assert (Vs:forall d,d<217\/235<d->forall j,v d j=s d j) by (intros;unfold v;rewrite plain_packing,Us by lia;reflexivity).
 assert (Old:forall d,d<227\/230<d\/d=229->forall j,z d j=v d j) by (intros;rewrite Z;apply slots_kept;assumption).
 assert (Prefix:forall j,j<=q->prefix (u 217) j=prefix (width_at s) j) by (intros;apply prefix_agrees;intros;apply widths_fetched;lia).
 assert (Width:u 217 r=ClosedTarget.size t) by (unfold u;rewrite widths_fetched by auto;unfold width_at;rewrite Kind,App;exact Size).
 destruct (row_params q s r R) as [Body [W [Arg L]]];fold u in Body,W,Arg,L;rewrite App in W,Arg,L;cbn [Nat.eqb] in W,L,Arg.
 assert (AB:reads_at u (u 234 r) arg) by (rewrite Arg;eapply read_changed;[exact RA|intros;apply Us;lia]).
 assert (BB:reads_at u (u 222 r) body) by (rewrite Body;eapply read_changed;[exact RB|intros;apply Us;lia]).
 destruct (packed_at q cap u r arg body (ClosedTarget.size t) R ltac:(rewrite Prefix by lia;exact Room) Width (eq_trans W BL) (eq_trans L AL) AB BB)
  as [Start [Last [Cut [Owners [Bits [Argument Kept]]]]]];fold v in Start,Last,Owners,Bits,Argument,Kept;
 rewrite (Prefix r (Nat.lt_le_incl _ _ R)) in Start,Last,Cut,Owners,Bits;fold a in Start,Last,Cut,Owners,Bits.
 split;[destruct r;[reflexivity|cbn [before] in *;rewrite Old by lia;exact Start]|];split;[rewrite Old by lia;exact Last|];split;[exact Cut|].
 unfold inputs;rewrite prefix_length;split;[rewrite Old,Kept by lia;exact Width|];split;[rewrite Old,Kept,W,BL by lia;reflexivity|];
 split;[rewrite Old,Kept,L,AL by lia;reflexivity|];split.
 - intros j J;destruct (Owners j J) as [O F];rewrite !Old by lia;split;[exact O|];split;[exact F|];
   destruct (slots_read cap v (a+j) r j ltac:(lia) O F) as [_ [_ Goal]];rewrite Z,Goal,!Vs by lia;
   rewrite (fword_kept s v _ _ _ j ltac:(intro;apply Vs;lia) ltac:(intro;apply Vs;lia));apply Tar,J.
 - split.
   + intros j B J;destruct (Owners j J) as [O F];destruct (slots_read cap v (a+j) r j ltac:(lia) O F) as [Word [Dep _]];
     rewrite Z,Word,Dep,Vs,App by lia;apply Bits;assumption.
   + rewrite Old by lia;eapply read_changed;[exact Argument|intros;apply Old;lia].
Qed.
Lemma emitted_keep cap p d:(d<239\/247<d)->forall j,semantics (owner_steps cap++emission cap) p d j=p d j.
Proof. intros P j;rewrite semantics_cat,emission_keep by lia;apply (proj2 (proj2 (open_owner_state cap p)));lia. Qed.
Lemma after_keep cap p d:(d<>247 /\d<>250 /\d<>251)->forall j,semantics (after_emit cap) p d j=p d j.
Proof. intros D j;unfold after_emit;cbn [semantics];rewrite !at_other by lia;reflexivity. Qed.
Lemma same_emitted cap p i r:i<cap->p 220 i=r->p 321 r=4->semantics (after_emit cap) p 247 i=p 247 i.
Proof. intros I O App;unfold after_emit;cbn [semantics];rewrite at_self by lia;rewrite choose_value;cbn [weak_at eq cell lit value calculate];rewrite !at_other,O,App by lia;reflexivity. Qed.
Theorem ordinary_beta q cap s r arg body t:r<q->s 320 r=3->s 321 r=4->prefix (width_at s) q<=cap->
 natural_formula s (s 324 r) (s 325 r) (s 326 r) t->width_word s (s 322 r)=ClosedTarget.size body->width_word s (s 323 r)=ClosedTarget.size arg->
 reads_at s (s 322 r/2) (annotate 0 body)->reads_at s (s 323 r/2) (annotate 0 arg)->
 semantics (ordinary q cap) s 276 r=Nat.b2n (generated_eq (annotate 0 arg) (annotate 0 body) (Intervals.prefix t)).
Proof.
 intros R Kind App Room Tar B A RB RA;set (p:=semantics (setup_open q cap) s);set (u:=semantics (owner_steps cap++emission cap) p);
 set (v:=semantics (after_emit cap) u);set (a:=prefix (width_at s) r);set (n:=ClosedTarget.size t);
 destruct (start_beta q cap s r (annotate 0 arg) (annotate 0 body) t R Kind App Room Tar ltac:(rewrite annotations,annotated_size;exact B)
 ltac:(rewrite annotations,annotated_size;exact A) RB RA) as [Start [End [Cut In]]];fold p a n in Start,End,Cut,In.
 pose proof (open_row q cap p r (Intervals.prefix t) (annotate 0 arg) (annotate 0 body) R) as E;rewrite Start,prefix_length in E;fold n in E;specialize (E End Cut In).
 assert (U:forall d,d<239\/247<d->forall j,u d j=p d j) by (intros;unfold u;apply (emitted_keep cap p d);assumption).
 assert (V:forall d,d<>247->d<>250->d<>251->forall j,v d j=u d j) by (intros;unfold v;apply after_keep;lia).
 destruct In as [Wid [_ [_ [Own _]]]];rewrite prefix_length in Wid,Own;fold n in Wid,Own.
 assert (Pre:before (u 218) r=a) by (destruct r;[reflexivity|cbn [before] in *;rewrite U by lia;exact Start]).
 assert (Same:semantics (result q cap) v 249 r=semantics (result q cap) u 249 r).
 { apply singleton_result;[exact R|rewrite Pre,!U,Wid by lia;exact End|rewrite Pre,U,Wid by lia;exact Cut|intros;apply V;lia|].
   intros j J;rewrite U,Wid in J by lia;rewrite Pre;split;[apply V;lia|apply (same_emitted cap u (a+j) r);[lia|rewrite U by lia;apply (proj1 (Own j J))|rewrite U by lia;unfold p;rewrite open_setup_keeps by lia;exact App]]. }
 rewrite ordinary_setup,!semantics_cat;cbn [semantics];rewrite at_self by lia;cbn [cell value];fold p;
 unfold open_program in E;rewrite !semantics_cat in E;unfold u in Same;rewrite semantics_cat in Same;unfold v,u in Same;rewrite semantics_cat in Same;now rewrite Same.
Qed.
