From Stdlib Require Import List PeanoNat Bool Lia.
From PTSrk Require Import -(notations) Syntax Context Typing Ranks.
From PTSrk.ExplicitPTS Require Import TheoremFile.
From PTSrk.ExplicitPTS Require CompactRecords CompactRefinement WordBounds CompactMachine.
From PTSrk.MM0Compiler.Explicit Require Mixed StockPlan StockRelease StockRecords Symbolic SymbolicWire Wire ConversionWire
  PhysicalRelease ReleaseMeaning GroundCallWire ReplayWork.
Import ListNotations.
Local Abbreviation req:=StockPlan.request.
Definition word c := match c with
 | Mixed.term k i=>(if k then 17 else 16)+64*i | Mixed.ref i=>18+64*i | Mixed.dummy i=>19+64*i
 | Mixed.invoke k i=>(if k then 21 else 20)+64*i | Mixed.hyp=>22 | Mixed.cast=>23 | Mixed.refl=>24
 | Mixed.sym=>25 | Mixed.cong=>26 | Mixed.unfold_=>27 | Mixed.cut=>28 | Mixed.store=>30 | Mixed.save=>31 end.
Record body := Body { initial:list nat; ops:Mixed.operations; commands:list (Mixed.command*Mixed.event);
  heap:list Mixed.cell; result:nat; proof:Mixed.witness; representative:nat->nat }.
Inductive role := data | assume (name:nat) (c:ReleaseMeaning.clause)
                       | prove (name:option nat) (c:ReleaseMeaning.clause) (p:body).
Record row := Row { packet:PhysicalRelease.packet; meaning:role }.
Definition raw r:=PhysicalRelease.decoded (packet r).
Definition shape r:=match meaning r,raw r with
 | data,ConversionWire.sort_row _ | data,ConversionWire.op_row _ _ _ _=>True
 | assume _ _,ConversionWire.assertion k _ _ None=>k=2
 | prove name _ p,ConversionWire.assertion k _ _ (Some (xs,_))=>
   k=(match name with Some _=>6|None=>14 end) /\ map fst xs=map (fun op=>word (fst op)) (commands p)
 | _,_=>False end.
Definition state := (nat*list ReleaseMeaning.law)%type.
Definition finished L site prior c p := ReleaseMeaning.semantics prior c (ops p) site /\
  Mixed.run (ops p) (ReleaseMeaning.hypotheses c) L ([],map Mixed.expr (initial p),0) (commands p)
    ([Mixed.proof (result p) (proof p)],heap p,length (ReleaseMeaning.hypotheses c)) /\ L (result p) (ReleaseMeaning.conclusion c).
Section Prefix.
Variable site:ReleaseMeaning.site. Variable spec:list ReleaseMeaning.public.
Inductive replay_row (L:nat->nat->Prop) : state->role->state->Prop :=
| metadata st : replay_row L st data st
| axiom_ k ls name c : ReleaseMeaning.agrees spec k name true c=true ->
    replay_row L (k,ls) (assume name c) (S k,ReleaseMeaning.Law c (ReleaseMeaning.axiom_name name)::ls)
| private k ls c p : finished L site ls c p ->
    replay_row L (k,ls) (prove None c p) (k,ReleaseMeaning.Law c (ReleaseMeaning.derived (proof p))::ls)
| publish k ls name c p : finished L site ls c p -> ReleaseMeaning.agrees spec k name false c=true ->
    replay_row L (k,ls) (prove (Some name) c p) (S k,ReleaseMeaning.Law c (ReleaseMeaning.derived (proof p))::ls).
Inductive history (L:nat->nat->Prop) : list row->state->Prop :=
| empty : history L [] (0,[])
| more rs st r final : history L rs st -> shape r -> replay_row L st (meaning r) final -> history L (rs++[r]) final.
Lemma verified L ls c p : finished L site ls c p -> ReleaseMeaning.verified site ls c (proof p) L.
Proof. intros [S [R E]];exists (ops p),(initial p),(commands p),(heap p),(result p);auto. Qed.
Lemma prefix L rs st : history L rs st -> ReleaseMeaning.prefix site spec L (fst st) (snd st).
Proof. induction 1;[constructor|]. destruct H1;cbn in *; eauto using ReleaseMeaning.accept_axiom,ReleaseMeaning.private,ReleaseMeaning.publish,verified. Qed.
End Prefix.

Definition exact (p:Mixed.pair) := StockPlan.compare false (fst p) (snd p).
Definition compare_event rep e := match e with
 | Mixed.transport _ b=>[StockPlan.compare true (rep b) (rep b)]
 | _=>map exact (Mixed.links e) end.
Definition body_requests c p :=
  StockPlan.reset::map (fun op=>StockPlan.field (word (fst op))) (commands p)++
  flat_map (fun op=>compare_event (representative p) (snd op)) (commands p)++
  [StockPlan.compare false (result p) (ReleaseMeaning.conclusion c)].
Definition markers (pool:bool) r := map StockPlan.field (if pool then PhysicalRelease.kind (raw r)::
  match raw r with ConversionWire.assertion _ _ _ (Some (ps,_))=>[length ps]|_=>[] end
  else ConversionWire.fields (raw r)).
Definition requests pool r := markers pool r++match meaning r with prove _ c p=>body_requests c p|_=>[] end.
Definition D tab rs := PhysicalRelease.physical tab (map raw rs).
Definition P rs := SymbolicWire.total ConversionWire.P (map raw rs).
Definition common k tab rs :=
  let pool:=negb (SymbolicWire.total ConversionWire.D (map raw rs)<=?D tab rs) in
  map StockPlan.field (if pool then [76;k;length tab]++tab else [75;k])++flat_map (requests pool) rs.
Lemma fields_true xs : Forall StockPlan.compatible (map StockPlan.field xs).
Proof. induction xs;constructor; auto;exact I. Qed.
Lemma source_gate rep O hs x c e y : Mixed.step O hs eq x c e y ->
  Forall StockPlan.compatible (compare_event rep e).
Proof. intro H;pose proof (Mixed.step_links _ _ _ _ _ _ _ H) as F.
  destruct e; unfold compare_event; try (apply Forall_map; exact F). constructor;[reflexivity|constructor]. Qed.
Lemma proof_ok ls site c p : finished eq site ls c p -> Forall StockPlan.compatible (body_requests c p).
Proof. intros [_ [R A]];unfold body_requests;constructor;[exact I|].
  repeat rewrite Forall_app;split;[apply Forall_map,Forall_forall;intros;exact I|].
  split;[|constructor;[exact A|constructor]]. induction R;[constructor|cbn;apply Forall_app;split;eauto using source_gate].
Qed.
Lemma compatible_file spec site rs st k tab : history site spec eq rs st ->
  Forall StockPlan.compatible (common k tab rs).
Proof.
  intro H. unfold common. apply Forall_app;split;[apply fields_true|].
  generalize (negb (SymbolicWire.total ConversionWire.D (map raw rs)<=?D tab rs)); intro pool.
  induction H;[constructor|]. rewrite flat_map_app; cbn [flat_map]; apply Forall_app;split;[exact IHhistory|].
  rewrite app_nil_r;unfold requests. apply Forall_app;split;[apply fields_true|].
  destruct H1; [constructor|constructor|eapply proof_ok|eapply proof_ok]; eassumption.
Qed.

Lemma event_evidence {g} (F:file g) rep e : Forall (StockPlan.observed F) (compare_event rep e) ->
  Forall (fun p:Mixed.pair=>StockPlan.in_file F (fst p) (snd p)) (Mixed.links e).
Proof. destruct e; unfold compare_event;intro H;try (rewrite Forall_map in H;exact H);cbn;constructor. Qed.
Lemma proof_evidence {g} (F:file g) ls site c p : finished eq site ls c p ->
  Forall (StockPlan.observed F) (body_requests c p) -> finished (StockPlan.in_file F) site ls c p.
Proof.
  intros [M [R A]] Obs. inversion Obs as [|? ? _ T];subst. apply Forall_app in T as [_ T].
  apply Forall_app in T as [G T]. inversion T;subst;split;[exact M|split;[|assumption]].
  eapply Mixed.run_evidence;[exact R|]. clear -G. induction (commands p);[constructor|].
  cbn in *; apply Forall_app in G as [L G]. apply Forall_app;split;auto;eapply event_evidence;eauto.
Qed.
Lemma file_evidence {g} (F:file g) site spec pool rs st : history site spec eq rs st ->
  Forall (StockPlan.observed F) (flat_map (requests pool) rs) -> history site spec (StockPlan.in_file F) rs st.
Proof.
  induction 1;intro X;[constructor|]. rewrite flat_map_app in X;apply Forall_app in X as [T Q].
  cbn [flat_map] in Q;rewrite app_nil_r in Q. unfold requests in Q;apply Forall_app in Q as [_ Q].
  eapply more; eauto. destruct H1; [constructor|now apply axiom_|apply private|apply publish];eauto using proof_evidence.
Qed.
Theorem total_file site spec rs st k tab (R:history site spec eq rs st) :
  let b:=StockPlan.compile (common k tab rs) (compatible_file spec site rs st k tab R) in
  checked_file (StockPlan.lib b) /\ history site spec (StockPlan.in_file (StockPlan.lib b)) rs st.
Proof.
  cbn zeta; set (b:=StockPlan.compile _ _);split;[apply StockPlan.total|].
  pose proof (StockPlan.one_file StockPlan.initial (StockPlan.blank StockPlan.initial) _ (compatible_file _ _ _ _ k tab R)) as [_ [F _]].
  fold b in F. unfold common in F;apply Forall_app in F as [_ F]. eapply file_evidence;eauto.
Qed.
Print Assumptions total_file.

Lemma last_row L site spec rs r final : history site spec L (rs++[r]) final ->
  exists st, history site spec L rs st /\ replay_row site spec L st (meaning r) final.
Proof. remember (rs++[r]) as xs eqn:X;intro H;destruct H.
  - symmetry in X;apply app_eq_nil in X as [_ X];discriminate.
  - apply app_inj_tail in X as [-> ->];eauto.
Qed.

Section Sound.
Variables n:nat. Variable G:Ctx nat n.
Variables car op pr:nat->Term nat n.
Variable legal:ReleaseMeaning.clause->ReleaseMeaning.world n->Prop.
Variable site:ReleaseMeaning.site.
Hypotheses (formation:forall c w j,legal c w->exists i,@typ nat RankSorts n G (ReleaseMeaning.classifier n car op pr c w j) (𝓤 i))
 (substitution:forall c d i args w, legal c w->site c d args=Some i->ReleaseMeaning.arguments c d i args-> ReleaseMeaning.fresh c d i->Forall (ReleaseMeaning.within d i)
   (map (ReleaseMeaning.arena d) (ReleaseMeaning.conclusion d::ReleaseMeaning.hypotheses d))->
   legal d (ReleaseMeaning.rebase n car op c d i w)).
Variable ax:nat->ReleaseMeaning.world n->list (Term nat n)->Term nat n.
Variable spec:list ReleaseMeaning.public.
Hypothesis axioms:forall k c name,nth_error spec k=Some (name,true,ReleaseMeaning.statement c)->
  forall w ts,legal c w->ReleaseMeaning.inputs n G car op pr c w ts ->
  @typ nat RankSorts n G (ax name w ts) (ReleaseMeaning.classifier n car op pr c w (ReleaseMeaning.conclusion c)).
Theorem named_stock_file {g} (F:file g) xs rs r k ls name c p :
  CompactRecords.represents xs (CompactRefinement.encode_file F) ->
  CompactMachine.out (WordBounds.run_records xs)=true -> meaning r=prove (Some name) c p ->
  history site spec (StockPlan.in_file F) (rs++[r]) (S k,ReleaseMeaning.Law c (ReleaseMeaning.derived (proof p))::ls) ->
  nth_error spec k=Some (name,false,ReleaseMeaning.statement c) /\
  forall w ts, legal c w->ReleaseMeaning.inputs n G car op pr c w ts ->
    exists t,@typ nat RankSorts n G t (ReleaseMeaning.classifier n car op pr c w (ReleaseMeaning.conclusion c)) /\
      ReleaseMeaning.denotes n car op site ax ls c w ts (proof p) t.
Proof.
  intros Rep accepted role H. apply (proj1 (proj1 (WordBounds.statement_length_bound xs F Rep))) in accepted.
  destruct (last_row _ _ _ _ _ _ H) as [prior [Pre Step]]. rewrite role in Step;inversion Step;subst.
  eapply ReleaseMeaning.named_theorem;[exact formation|exact substitution|exact axioms| | |eassumption].
  - apply ReleaseMeaning.prefix_change with (L:=StockPlan.in_file F);[apply (prefix _ _ _ _ _ Pre)|intros a b Q;exact (StockPlan.checked_link F a b accepted Q)].
  - eapply ReleaseMeaning.verified_change;[eapply verified;eassumption|intros a b Q;exact (StockPlan.checked_link F a b accepted Q)].
Qed.
Corollary compile_named k (tab:list nat) rs r ls name c p :
  meaning r=prove (Some name) c p ->
  history site spec eq (rs++[r]) (S k,ReleaseMeaning.Law c (ReleaseMeaning.derived (proof p))::ls) ->
  exists b:StockPlan.buffer,
    CompactMachine.out (WordBounds.run_records (StockRecords.records (StockPlan.lib b)))=true /\
    history site spec (StockPlan.in_file (StockPlan.lib b)) (rs++[r])
      (S k,ReleaseMeaning.Law c (ReleaseMeaning.derived (proof p))::ls) /\
    nth_error spec k=Some (name,false,ReleaseMeaning.statement c) /\
    forall w ts, legal c w->ReleaseMeaning.inputs n G car op pr c w ts ->
      exists t,@typ nat RankSorts n G t (ReleaseMeaning.classifier n car op pr c w (ReleaseMeaning.conclusion c)) /\
        ReleaseMeaning.denotes n car op site ax ls c w ts (proof p) t.
Proof.
  intros last H. set (b:=StockPlan.compile (common k tab (rs++[r])) (compatible_file spec site _ _ k tab H)).
  destruct (total_file _ _ _ _ k tab H) as [C R];fold b in C,R.
  set (xs:=StockRecords.records (StockPlan.lib b));pose proof (StockRecords.complete _ _ _ (StockPlan.emitted b)) as E.
  assert (accept:CompactMachine.out (WordBounds.run_records xs)=true) by (apply (proj2 (proj1 (WordBounds.statement_length_bound xs _ E))); exact C).
  exists b;split;[exact accept|split;[exact R|]]. eapply named_stock_file;eauto.
Qed.
End Sound.

Lemma event_count rep e : length (compare_event rep e)<=1+fst (Mixed.effect e).
Proof. destruct e;cbn [compare_event];rewrite ?length_map;cbn [Mixed.links Mixed.effect fst length];try lia.
  rewrite length_app,length_combine;cbn;lia. Qed.
Lemma gate_count rep cs : length (flat_map (fun op:Mixed.command*Mixed.event=>compare_event rep (snd op)) cs)<=
  length cs+fold_right (fun k n=>fst k+n) 0 (map (fun op=>Mixed.effect (snd op)) cs).
Proof. induction cs as [|[c e] cs IH];cbn [flat_map map fold_right length snd];[lia|].
  rewrite length_app;pose proof (event_count rep e);lia. Qed.
Lemma proof_length ls site c p : finished eq site ls c p -> length (body_requests c p)<=2+3*length (commands p).
Proof.
  intros [_ [R A]]. pose proof (Mixed.proof_projection _ _ _ _ _ _ R) as P.
  pose proof (GroundCallWire.operand_budget _ _ _ P) as N; rewrite length_map in N.
  cbn [Mixed.height fst Mixed.depth] in N. unfold body_requests;cbn [length];rewrite !length_app,length_map.
  pose proof (gate_count (representative p) (commands p));cbn [length];lia.
Qed.
Definition header_cost pool r := if pool:bool then 2 else 5*ConversionWire.D (raw r).
Lemma marker_budget pool r : length (markers pool r)<=header_cost pool r.
Proof. unfold markers,header_cost;rewrite length_map;destruct pool.
  - destruct (raw r) as [| |k ps u [[xs g]|]];reflexivity || (cbn;lia).
  - apply ConversionWire.field_count.
Qed.
Lemma shaped_length r ls site c name p : shape r -> meaning r=prove name c p ->
  finished eq site ls c p -> length (body_requests c p)<=2+3*ConversionWire.P (raw r).
Proof.
  intros Sh role F;pose proof (proof_length _ _ _ _ F) as B. unfold shape in Sh; rewrite role in Sh.
  destruct (raw r) as [| |k ps u [[xs g]|]];try contradiction. destruct Sh as [_ E].
  apply (f_equal (@length _)) in E;rewrite !length_map in E;cbn [ConversionWire.P]. now rewrite <-E in B.
Qed.
Lemma total_app {X} (f:X->nat) xs ys : SymbolicWire.total f (xs++ys)=SymbolicWire.total f xs+SymbolicWire.total f ys.
Proof. induction xs;cbn;lia. Qed.
Lemma request_budget pool site spec rs st : history site spec eq rs st ->
  length (flat_map (requests pool) rs)<=SymbolicWire.total (header_cost pool) rs+2*length rs+3*P rs.
Proof.
  induction 1;[reflexivity|]. rewrite flat_map_app,length_app;cbn [flat_map];rewrite app_nil_r.
  unfold P in *;rewrite map_app,!total_app,length_app;cbn [map SymbolicWire.total length].
  unfold requests at 2;rewrite length_app;pose proof (marker_budget pool r) as B.
  remember (meaning r) as v eqn:role; destruct H1; cbn [length];try lia.
  all:pose proof (shaped_length r ls site c _ p H0 (eq_sym role) H1);lia.
Qed.
Lemma header_total rs pool : SymbolicWire.total (header_cost pool) rs=
  if pool then 2*length rs else 5*SymbolicWire.total ConversionWire.D (map raw rs).
Proof. destruct pool;induction rs;cbn [header_cost length SymbolicWire.total map];lia. Qed.
Theorem plan_length k tab rs site spec st : history site spec eq rs st ->
  length (common k tab rs)<=3+7*D tab rs+3*P rs.
Proof.
  intro H;unfold common. rewrite length_app,length_map. destruct (Nat.leb_spec0 (SymbolicWire.total ConversionWire.D (map raw rs)) (D tab rs));
  cbn [negb length List.app];pose proof (fun pool=>request_budget pool _ _ _ _ H) as B.
  all: unfold D,PhysicalRelease.physical in *;rewrite length_map in *.
  - specialize (B false);rewrite header_total in B;lia.
  - specialize (B true);rewrite header_total in B;lia.
Qed.
Print Assumptions named_stock_file.
Print Assumptions plan_length.

Lemma entry_ceiling w (width:forall i,w i<=16) (zero:w 0=1) (one:w 1=1) es :
  ConversionWire.bytes w es<=73*length es.
Proof. induction es as [|[[k| |i j]|j i k] es H];try reflexivity;
  rewrite ConversionWire.bytes_cons;cbn [length ConversionWire.write].
  - pose proof (SymbolicWire.mark_size w width zero one k);lia.
  - pose proof (SymbolicWire.fresh_size w zero one);lia.
  - pose proof (SymbolicWire.port_size w width zero one i j);lia.
  - pose proof (ConversionWire.citation_size w width zero one j i k);cbn [ConversionWire.write] in H0;lia.
Qed.
Theorem emitted_bounds k tab rs site spec st (H:history site spec eq rs st) w :
  (forall i,w i<=16) -> w 0=1 -> w 1=1 -> Forall PhysicalRelease.aligned (map packet rs) ->
  let b:=StockPlan.compile (common k tab rs) (compatible_file spec site rs st k tab H) in
  let xs:=StockRecords.records (StockPlan.lib b) in let es:=StockPlan.stream b in
  let N:=length (tab++flat_map PhysicalRelease.packet_bytes (map packet rs)) in
  36+Wire.size w (ConversionWire.payload es)<=490+1022*D tab rs+438*P rs /\
  Forall (fun e=>Wire.size w (ConversionWire.classifier e)<=35) es /\
  CompactMachine.out (WordBounds.run_records xs)=true /\
  CompactMachine.visits (WordBounds.run_records xs)<=20*(56+126*N) /\
  WordBounds.live_words (WordBounds.run_records xs)<=24*(56+126*N).
Proof.
  intros width zero one aligned b xs es N.
  pose proof (StockPlan.one_file StockPlan.initial (StockPlan.blank StockPlan.initial) _ (compatible_file _ _ _ _ k tab H)) as [_ [_ C]].
  change (length es<=0+2*length (common k tab rs)) in C.
  pose proof (plan_length k tab _ _ _ _ H); pose proof (StockRecords.complete _ _ _ (StockPlan.emitted b)) as R.
  destruct (StockRelease.stock_bounds _ _ _ xs (StockPlan.emitted b) R) as [A [B L]];fold es in B,L.
  pose proof (PhysicalRelease.unique_source_charge tab (map packet rs) aligned) as Q;rewrite map_map in Q.
  change (D tab rs+P rs<=N) in Q.
  split;[unfold ConversionWire.payload;change (36+(w (length es)+ConversionWire.bytes w es)<=490+1022*D tab rs+438*P rs);
    pose proof (entry_ceiling _ width zero one es); specialize (width (length es));lia|].
  split;[apply Forall_forall;intros; eapply ConversionWire.largest_statement;eauto|].
  split;[exact A|split;lia].
Qed.
Print Assumptions emitted_bounds.
Print Assumptions compile_named.
