From Stdlib Require Import List PeanoNat Bool.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.ExplicitPTS Require Import TheoremFile.
From PTSrk.MM0Compiler.Explicit Require GateReplay DispatchIO.
Import ListNotations.
Local Abbreviation abs:=CompactRefinement.absolute.

(** Give each slot its actual parsed stock proof. The public classifier fixes
    both endpoints even when the recipient supplies a different proof there.
    Tag owners are ghost data; only absolute slot numbers appear on the wire. *)
Record book:=Book { size:nat; library:file size; owners:Fin size->option nat;
 tags:nat->option (Fin size); saved:nat->option (Fin size); emitted:list ConversionWire.entry }.
Definition good b:=Symbolic.marked (library b) (owners b) /\
 forall k i,tags b k=Some i->owners b i=Some k.
Definition absent {X:Type}:nat->option X:=fun _=>None.
Definition start:=Book 0 empty_file (fun _=>None) absent absent [].
Definition lift {g} (f:nat->option(Fin g)) k:=option_map fsucc (f k).
Definition view b:=WordPlan.Ram (size b) (emitted b) (fun k=>option_map abs (tags b k)) (fun k=>option_map abs (saved b k)).
Lemma map_up {g} (x:option(Fin g)) : option_map abs (option_map fsucc x)=option_map abs x.
Proof. destruct x;cbn [option_map];[now rewrite WordPlan.up|reflexivity]. Qed.
(** Pointwise bank equality suffices; no extensionality axiom is needed. *)
Definition mirrors r s:=WordPlan.top r=WordPlan.top s /\ WordPlan.output r=WordPlan.output s /\
 (forall k,WordPlan.tags r k=WordPlan.tags s k) /\ (forall k,WordPlan.saved r k=WordPlan.saved s k).
Definition supply:=forall g,compact g g.
Section Reader.
Variable proof_at:supply.
Definition plain b e T:=Book (S(size b)) (entry (library b) (proof_at (size b)) T)
 (fin_match None (owners b)) (lift (tags b)) (lift (saved b)) (e::emitted b).
Definition tag b k:=Book (S(size b)) (entry (library b) (proof_at (size b)) (𝓤 1))
 (fin_match (Some k) (owners b)) (StockPlan.put (lift (tags b)) k fzero) (lift (saved b)) (ConversionWire.fresh::emitted b).
Definition remember b k (p:Fin(size b)):=Book (size b) (library b) (owners b) (tags b)
 (StockPlan.put (saved b) k p) (emitted b).
Definition reset b:=Book (size b) (library b) (owners b) absent absent (emitted b).
Lemma plain_ok b e T :good b->good (plain b e T).
Proof. intros [M N];split;[apply Symbolic.mark_plain;exact M|];intros k i;cbn [plain tags owners];unfold lift;destruct (tags b k) eqn:E;
 intros I;inversion I;subst;apply N,E. Qed.
Lemma tag_ok b k : good b->good (tag b k).
Proof. intros [M N];split;[apply Symbolic.mark_type;exact M|];intros x i;cbn [tag tags owners];unfold StockPlan.put,lift;
 destruct (Nat.eqb_spec x k) as [->|D];[intros [= <-];reflexivity|];
 destruct (tags b x) eqn:E;intros I;inversion I;subst;apply N,E. Qed.
Lemma remembered b k p : good b ->good (remember b k p).
Proof. auto. Qed.
Lemma mirror_plain s b e T :mirrors (view b) s->mirrors (view (plain b e T)) (WordPlan.push e s).
Proof. intros [N [W [K P]]];repeat split;cbn [view plain WordPlan.top WordPlan.output WordPlan.tags WordPlan.saved WordPlan.push emitted size tags saved] in *;try congruence;
 intro;unfold lift;rewrite map_up;auto. Qed.
Lemma mirror_tag s b k :mirrors (view b) s->
 mirrors (view (tag b k)) (WordPlan.names (WordPlan.push ConversionWire.fresh s) k (WordPlan.top s)).
Proof. intros [N [W [K P]]];repeat split;cbn [view tag WordPlan.top WordPlan.output WordPlan.tags WordPlan.saved WordPlan.push WordPlan.names emitted size tags saved] in *;try congruence.
 - intro j;unfold StockPlan.put,lift;destruct (Nat.eqb j k);[cbn [option_map];now rewrite WordPlan.zero,N|now rewrite map_up].
 - intro;unfold lift;rewrite map_up;auto. Qed.
Lemma mirror_remember s b k p j : mirrors (view b) s->abs p=j->
 mirrors (view (remember b k p)) (WordPlan.ports s k j).
Proof. intros [N [W [K P]]] E;repeat split;cbn [remember view WordPlan.ports WordPlan.saved size saved] in *;auto.
 intro x;unfold StockPlan.put;destruct (Nat.eqb x k);cbn;congruence || apply P. Qed.

Definition close b key (i j:Fin(size b)) (share:bool):=
 let T:=Sharing.arr (var i) (var j) in
 if share then match saved b key with
 |Some q=>plain b (ConversionWire.cite (abs q) (abs i) (abs j)) T
 |None=>let t:=plain b (ConversionWire.port (abs i) (abs j)) T in remember t key fzero end
 else plain b (ConversionWire.port (abs i) (abs j)) T.
Lemma close_mirrors s b key i j share : mirrors (view b) s ->
 mirrors (view (close b key i j share)) (DispatchIO.finish s key (abs i) (abs j) share).
Proof. intro M;unfold close,DispatchIO.finish;destruct share;[|apply mirror_plain,M].
 pose proof (proj2 (proj2 (proj2 M)) key) as H;cbn [view WordPlan.saved] in H;rewrite <-H.
 destruct (saved b key);[apply mirror_plain,M|apply mirror_remember;[apply mirror_plain,M|change (abs (@fzero (size b))=WordPlan.top s);rewrite WordPlan.zero;exact (proj1 M)]]. Qed.
Lemma close_evidence b key i j share a z :good b->owners b i=Some a->owners b j=Some z->
 let out:=close b key i j share in good out /\ StockPlan.extends (library b) (library out) /\ StockPlan.in_file (library out) a z.
Proof. intros G A Z;unfold close;destruct share;[destruct (saved b key)|].
 all:split;[first [apply plain_ok,G|apply remembered,plain_ok,G]|].
 all:split;[apply StockPlan.later,StockPlan.here|].
 all:exists (size b),(library b),(owners b),(proof_at (size b)),i,j;split;
 [apply StockPlan.here|split;[exact (proj1 G)|auto]]. Qed.

Definition right b a z (i:Fin(size b)) share:=match tags b z with
 |Some j=>close b a i j share|None=>close (tag b z) a (fsucc i) fzero share end.
Definition advance b r:=match r with StockPlan.field n=>plain b (ConversionWire.marker n) (𝓤 0)
 |StockPlan.reset=>reset b |StockPlan.compare share a z=>match tags b a with
 |Some i=>right b a z i share|None=>right (tag b a) a z fzero share end end.
Lemma right_mirrors b s a z i share : mirrors (view b) s ->
 mirrors (view (right b a z i share))
   (let '(j,t):=DispatchIO.label s z in DispatchIO.finish t a (abs i) j share).
Proof. intro M;unfold right,DispatchIO.label;pose proof (proj1 (proj2 (proj2 M)) z) as T;cbn [view WordPlan.tags] in T;rewrite <-T.
 destruct (tags b z) as [j|];cbn [option_map];[apply close_mirrors,M|].
 pose proof (close_mirrors _ (tag b z) a (fsucc i) fzero share (mirror_tag _ _ z M)) as H.
 change (mirrors (view (close (tag b z) a (fsucc i) fzero share))
  (DispatchIO.finish (WordPlan.names (WordPlan.push ConversionWire.fresh s) z (WordPlan.top s)) a
     (abs (@fsucc (size b) i)) (abs (@fzero (size b))) share)) in H.
 rewrite (WordPlan.up i),(WordPlan.zero (size b)) in H;replace (WordPlan.top s) with (size b) at 2 by exact (proj1 M);exact H. Qed.
Lemma numeric b s r : mirrors (view b) s ->mirrors (view (advance b r)) (DispatchIO.issue s r).
Proof. intro M;destruct r as [n|sh a z|];cbn [advance DispatchIO.issue WordPlan.advance];[apply mirror_plain,M| |].
 - unfold DispatchIO.label at 1;pose proof (proj1 (proj2 (proj2 M)) a) as T;cbn [view WordPlan.tags] in T;rewrite <-T.
   destruct (tags b a) as [i|];cbn [option_map];[apply right_mirrors,M|].
   pose proof (right_mirrors (tag b a) _ a z fzero sh (mirror_tag _ _ a M)) as H.
   set (t:=WordPlan.names (WordPlan.push ConversionWire.fresh s) a (WordPlan.top s)) in *.
   change (mirrors (view (right (tag b a) a z fzero sh))
     (let '(j,u):=DispatchIO.label t z in DispatchIO.finish u a (abs (@fzero (size b))) j sh)) in H.
   rewrite WordPlan.zero in H;rewrite <-(proj1 M);exact H.
 - destruct M as [N [W _]];repeat split;auto. Qed.
Lemma right_proves b a z i share :good b->owners b i=Some a->let out:=right b a z i share in
 good out /\ StockPlan.extends (library b) (library out) /\ StockPlan.in_file (library out) a z.
Proof. intros G A;unfold right;destruct (tags b z) as [j|] eqn:J.
 - exact (close_evidence _ _ _ _ _ _ _ G A (proj2 G _ _ J)).
 - destruct (close_evidence (tag b z) a (fsucc i) fzero share a z (tag_ok _ _ G) A eq_refl) as [K [E F]].
   split;auto;split;auto;eapply StockPlan.trans;[apply StockPlan.later,StockPlan.here|exact E]. Qed.
Lemma one b r :good b->let out:=advance b r in good out /\ StockPlan.extends (library b) (library out) /\ StockPlan.observed (library out) r.
Proof. intro G;destruct r as [n|sh a z|];cbn [advance StockPlan.observed].
 - split;[apply plain_ok,G|split;[apply StockPlan.later,StockPlan.here|exact I]].
 - destruct (tags b a) as [i|] eqn:A;[exact (right_proves _ _ _ _ _ G (proj2 G _ _ A))|].
   destruct (right_proves (tag b a) a z fzero sh (tag_ok _ _ G) eq_refl) as [K [E F]];
   split;auto;split;auto;eapply StockPlan.trans;[apply StockPlan.later,StockPlan.here|exact E].
 - split;[split;[exact (proj1 G)|discriminate]|split;[constructor|exact I]]. Qed.
Definition run rs b:=fold_left advance rs b.
Theorem reader rs :forall b s,good b->mirrors (view b) s-> let out:=run rs b in
 mirrors (view out) (DispatchIO.run rs s) /\ StockPlan.extends (library b) (library out) /\
 Forall (StockPlan.observed (library out)) rs.
Proof. induction rs as [|r rs IH];intros b s G M;[split;[exact M|split;constructor]|].
 destruct (one b r G) as [K [X E]];destruct (IH _ _ K (numeric b s r M)) as [N [Y O]];
 split;[exact N|split;[eapply StockPlan.trans;eauto|constructor;[|exact O]]].
 destruct r;try exact I;eapply StockPlan.in_larger;eauto. Qed.
Theorem public_slots rs :let out:=run rs start in
 emitted out=WordPlan.output (DispatchIO.run rs WordPlan.start) /\ Forall (StockPlan.observed (library out)) rs.
Proof. destruct (reader rs start WordPlan.start) as [N [_ O]];
 [split;[constructor|discriminate]|repeat split|exact (conj (proj1 (proj2 N)) O)]. Qed.
Theorem separation rs :checked_file (library (run rs start))->Forall StockPlan.compatible rs.
Proof. intro C;pose proof (proj2 (public_slots rs)) as O;apply Forall_forall;intros r I;
 apply (proj1 (Forall_forall _ _) O) in I;destruct r;try exact Logic.I.
 apply Symbolic.linked_equal,(StockPlan.checked_link _ _ _ C I). Qed.
End Reader.
Print Assumptions public_slots.
Print Assumptions separation.

Definition actual_file choose k table rs:=library (run choose (Release.common k table rs) start).
Theorem recovered_history choose k table m v spec views rs st :
 GateReplay.physical_prefix v spec m views=Some(rs,st)->
 Release.history (GateReplay.site v) spec (StockPlan.in_file (actual_file choose k table rs)) rs st.
Proof. intro P;pose proof (proj2 (public_slots choose (Release.common k table rs))) as A.
 fold (actual_file choose k table rs) in A;unfold Release.common at 2 in A;apply Forall_app in A as [_ A].
 exact (proj1 (GateReplay.public_history _ _ _ _ _ _ _ _ P A)). Qed.

(** The named file theorem now takes a completed byte/word computation,
    the independent public input and the actual stock acceptance. The
    parser's record representation identifies the actual supplied proofs. *)
Section Named.
Variable n:nat. Variable G:Ctx nat n.
Variables car op pr:nat->Term nat n.
Variable legal:ReleaseMeaning.clause->ReleaseMeaning.world n->Prop.
Variable v:ReleaseMeaning.clause->ReleaseMeaning.clause->list nat->option ArenaChecks.substitution.
Variable ax:nat->ReleaseMeaning.world n->list (Term nat n)->Term nat n.
Variable spec:list ReleaseMeaning.public.
Hypotheses (formation:forall c w j,legal c w->exists i,@Typing.typ nat Ranks.RankSorts n G (ReleaseMeaning.classifier n car op pr c w j) (𝓤 i))
 (substitution:forall c d i args w, legal c w->GateReplay.site v c d args=Some i->ReleaseMeaning.arguments c d i args->ReleaseMeaning.fresh c d i->
 Forall (ReleaseMeaning.within d i) (map (ReleaseMeaning.arena d) (ReleaseMeaning.conclusion d::ReleaseMeaning.hypotheses d))->
 legal d (ReleaseMeaning.rebase n car op c d i w))
 (axioms:forall k c name,nth_error spec k=Some(name,true,ReleaseMeaning.statement c)->
 forall w ts,legal c w->ReleaseMeaning.inputs n G car op pr c w ts ->
 @Typing.typ nat Ranks.RankSorts n G (ax name w ts) (ReleaseMeaning.classifier n car op pr c w (ReleaseMeaning.conclusion c))).
Theorem named_port_file choose table m views rs r k name c p ls records :
 GateReplay.physical_prefix v spec m views=Some(rs++[r],(S k,ReleaseMeaning.Law c (ReleaseMeaning.derived (Release.proof p))::ls))->
 Release.meaning r=Release.prove (Some name) c p->
 let F:=actual_file choose k table (rs++[r]) in
 CompactRecords.represents records (CompactRefinement.encode_file F)->
 CompactMachine.out (WordBounds.run_records records)=true ->
 nth_error spec k=Some(name,false,ReleaseMeaning.statement c) /\
 forall w ts,legal c w->ReleaseMeaning.inputs n G car op pr c w ts->
 exists t,@Typing.typ nat Ranks.RankSorts n G t (ReleaseMeaning.classifier n car op pr c w (ReleaseMeaning.conclusion c)) /\
 ReleaseMeaning.denotes n car op (GateReplay.site v) ax ls c w ts (Release.proof p) t.
Proof. intros P L F R C;apply (Release.named_stock_file n G car op pr legal (GateReplay.site v)
 formation substitution ax spec axioms F records rs r k ls name c p R C L).
 exact (recovered_history choose k table m v spec views _ _ P). Qed.
End Named.
Print Assumptions recovered_history.
Print Assumptions named_port_file.

Theorem named_manifest choose k table rows bytes :
 let rs:=Release.common k table rows in let out:=run choose rs start in
 checked_file (library out)->Forall ByteRelease.representable (rev (emitted out))->
 Forall PublicRead.good rows->PublicFrames.recipient rs bytes=true->
 let pooled:=negb(SymbolicWire.total ConversionWire.D (map Release.raw rows)<=?Release.D table rows) in
 PublicFrames.claim rs bytes=Some(k,(if pooled then Some table else None),map (PublicRead.row_data pooled) rows).
Proof. intros rs out C B G P;pose proof (separation choose rs C) as H.
 unfold out in B;rewrite (proj1 (public_slots choose rs)) in B;
 rewrite (DispatchIO.run_compatible _ _ H),(WordPlan.emitted rs H) in B.
 eapply (PublicFrames.claim_at_eof k table rows H bytes B G P). Qed.
Print Assumptions named_manifest.
