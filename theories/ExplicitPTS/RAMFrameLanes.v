From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMParallelFrame PRAMProgram PRAMScan PRAMRows.
Import ListNotations.

(** The high bits of a physical opcode identify its field kind. The three
    low bits identify the constructor in that kind. Zero is reserved for
    an invalid opcode. Payloads occupy a separate word. *)
Definition klass k := match k with raw=>1 | term=>2 | trail=>3 | arrows=>4 | ctx=>5 | claim=>6 | library=>7 end.
Definition opcode t := match t with
  | rSort _=>8 | rVar _=>9 | rGlobal _=>10 | rPi=>11 | rLam=>12 | rApp=>13
  | eSort _=>16 | eVar _=>17 | eGlobal _=>18 | ePi=>19 | eLam=>20 | eApp=>21 | eCast=>22 | eUse _=>23
  | Framing.path=>24 | done=>32 | step _=>33 | cEmpty=>40 | cExtend=>41 | judgment=>48 | emptyFile=>56 | entry=>57 end.
Definition tags xs i := match nth_error xs i with Some (Cell (Some t) _) => opcode t | _ => 0 end.
Definition ends xs i := match nth_error xs i with Some r => limit r | _ => 0 end.
Definition mem xs := banks (tags xs) (ends xs).
Definition andE a b := Select a b (Const 0).
Definition negE a := eqE a (Const 0).
Definition kindE addr := Half (Half (Half (ReadAt LeftBank addr))).
Definition headerE n k a := andE (ltE a (Const n))
  (andE (eqE (kindE a) (Const (klass k)))
    (andE (ltE a (ReadAt RightBank a)) (negE (ltE (Const n) (ReadAt RightBank a))))).
Definition has_header xs k p := match header xs k p with Some _=>true | None=>false end.

Lemma kind_number t : opcode t / 2 / 2 / 2 = klass (fst (layout t)).
Proof. destruct t; reflexivity. Qed.
Lemma klass_eq a b : (klass a =? klass b) = if kind_eq a b then true else false.
Proof. destruct a,b; reflexivity. Qed.
Lemma and_eval m i r a b x y : eval m i r a = Nat.b2n x -> eval m i r b = Nat.b2n y ->
  eval m i r (andE a b) = Nat.b2n (x && y).
Proof. intros E F; unfold andE; cbn [eval]; rewrite E; destruct x; auto. Qed.
Lemma not_eval m i r a x : eval m i r a = Nat.b2n x -> eval m i r (negE a) = Nat.b2n (negb x).
Proof. intro E; cbn [negE eqE eval calculate]; rewrite E; destruct x; reflexivity. Qed.
Lemma header_eval xs k p a i r : eval (mem xs) i r a = p ->
  eval (mem xs) i r (headerE (length xs) k a) = Nat.b2n (has_header xs k p).
Proof.
  intro E; unfold headerE, has_header,header.
  assert (G : eval (mem xs) i r (ltE a (Const (length xs))) = Nat.b2n (p <? length xs)).
  { cbn [ltE eval calculate]; now rewrite E. }
  destruct (Nat.ltb_spec0 p (length xs)) as [B|B].
  - assert (T : nth_error xs p <> None) by (apply nth_error_Some;lia).
    destruct (nth_error xs p) as [[[t|] j]|] eqn:N; try congruence;
      unfold andE; cbn [eval]; rewrite G; cbn [Nat.b2n Nat.eqb].
    + cbn [eqE kindE ltE negE eval calculate]; rewrite E; cbn [mem banks]; unfold tags,ends; rewrite N;
      cbn [limit]; rewrite kind_number,klass_eq; destruct (kind_eq (fst (layout t)) k); [|reflexivity].
      destruct (Nat.ltb_spec0 p j), (Nat.ltb_spec0 (length xs) j), (Nat.leb_spec0 j (length xs)); try lia; reflexivity.
    + cbn [eqE kindE ltE negE eval calculate]; rewrite E; cbn [mem banks]; unfold tags; rewrite N; destruct k; reflexivity.
  - assert (T : nth_error xs p = None) by (apply nth_error_None;lia); rewrite T.
    unfold andE; cbn [eval]; now rewrite G.
Qed.

Definition reject := Publish Lane (Const 1).
Definition test c := Publish Lane (Select c (Const 0) (Const 1)).
Fixpoint fields_code n (ks : list kind) := match ks with
  | nil => test (eqE (Var KeyReg) (ReadAt RightBank Lane))
  | k::rest => Branch (headerE n k (Var KeyReg))
      (Assign KeyReg (ReadAt RightBank (Var KeyReg)) (fields_code n rest)) reject end.

Lemma fields_value xs ks p i r : r KeyReg = p ->
  execute (mem xs) i r (fields_code (length xs) ks) = (i,
    match walk xs ks p with Some j => if j =? ends xs i then 0 else 1 | None=>1 end).
Proof.
  revert p r; induction ks as [|k ks IH]; intros p r R.
  - cbn [fields_code test eqE walk execute eval calculate mem banks]; rewrite R; destruct (p =? ends xs i); reflexivity.
  - cbn [fields_code execute]; rewrite (header_eval xs k p (Var KeyReg) i r R).
    unfold has_header; cbn [walk]; destruct (header xs k p) as [j|] eqn:E; [|reflexivity].
    cbn [Nat.b2n Nat.eqb eval mem banks]; rewrite R; apply IH.
    cbn [setreg]; apply header_spec in E as [t [N _]]; unfold ends; now rewrite N.
Qed.

Definition catalog := [rSort 0;rVar 0;rGlobal 0;rPi;rLam;rApp;eSort 0;eVar 0;eGlobal 0;ePi;eLam;eApp;eCast;eUse 0;
  Framing.path;done;step 0;cEmpty;cExtend;judgment;emptyFile;entry].
Fixpoint choose (ts : list tag) (f : tag -> program) := match ts with
  | [] => reject | t::rest => Branch (eqE (ReadAt LeftBank Lane) (Const (opcode t))) (f t) (choose rest f) end.
Definition which ts id := find (fun t => opcode t =? id) ts.
Lemma choice_value xs i r ts f : execute (mem xs) i r (choose ts f) =
  match which ts (tags xs i) with Some t => execute (mem xs) i r (f t) | None => (i,1) end.
Proof.
  induction ts as [|t ts IH]; [reflexivity|]; cbn [choose execute eqE eval calculate mem banks which find] in *.
  rewrite (Nat.eqb_sym (tags xs i) (opcode t)); destruct (opcode t =? tags xs i); [reflexivity|exact IH].
Qed.
Definition zero_payload t := match t with rSort _=>rSort 0 | rVar _=>rVar 0 | rGlobal _=>rGlobal 0 |
  eSort _=>eSort 0 | eVar _=>eVar 0 | eGlobal _=>eGlobal 0 | eUse _=>eUse 0 | step _=>step 0 | _=>t end.
Lemma chosen t : which catalog (opcode t) = Some (zero_payload t).
Proof. destruct t; reflexivity. Qed.
Lemma chosen_layout t : layout (zero_payload t) = layout t.
Proof. destruct t; reflexivity. Qed.

Definition local_code n := Assign KeyReg (plusE Lane (Const 1)) (choose catalog (fun t=>fields_code n (snd (layout t)))).
Lemma local_value xs i r : execute (mem xs) i r (local_code (length xs)) =
  (i,if local_ok xs i then 0 else 1).
Proof.
  unfold local_code; cbn [execute]; rewrite choice_value. unfold tags,local_ok.
  destruct (nth_error xs i) as [[[t|] j]|] eqn:N; try reflexivity.
  rewrite chosen,chosen_layout. rewrite fields_value with (p:=S i) by (cbn [setreg plusE calculate eval];lia).
  unfold ends; rewrite N; cbn [limit]; destruct (walk xs (snd (layout t)) (S i)); reflexivity.
Qed.

Definition root_bit xs k := match header xs k 0 with Some z=>z =? length xs | None=>false end.
Definition root_code n k := andE (headerE n k (Const 0)) (eqE (ReadAt RightBank (Const 0)) (Const n)).
Lemma root_value xs k i r : eval (mem xs) i r (root_code (length xs) k) = Nat.b2n (root_bit xs k).
Proof.
  unfold root_code,andE,root_bit; cbn [eval]; rewrite (header_eval xs k 0 (Const 0) i r eq_refl).
  unfold has_header; destruct (header xs k 0) as [j|] eqn:E; [|reflexivity].
  apply header_spec in E as [t [N _]]; cbn [Nat.b2n Nat.eqb eqE eval calculate mem banks]; unfold ends; now rewrite N.
Qed.
Definition program_for n k := Branch (eqE Lane (Const 0))
  (Branch (root_code n k) (local_code n) reject) (local_code n).
Definition valid_at xs k i := if i =? 0 then root_bit xs k && local_ok xs i else local_ok xs i.
Lemma program_value xs k i r : execute (mem xs) i r (program_for (length xs) k) =
  (i,if valid_at xs k i then 0 else 1).
Proof.
  unfold program_for,valid_at; cbn [execute eqE calculate eval]; destruct (i =? 0); [|apply local_value].
  rewrite root_value; destruct (root_bit xs k); [apply local_value|reflexivity].
Qed.
Definition lane_stage xs k := Stage (length xs) (mem xs) (program_for (length xs) k) (indicator_zero (valid_at xs k)).
Lemma lane_legal xs k : legal_stage (lane_stage xs k).
Proof.
  unfold legal_stage,write_at; cbn [lane_stage output inputs local lanes]; setoid_rewrite program_value.
  unfold indicator_zero; cbn [fst snd]; auto.
Qed.
Definition stages xs k := lane_stage xs k :: scan_stages (indicator_zero (valid_at xs k)) (length xs) (scan_depth (length xs)).
Definition frame_bit xs k := match length xs with 0=>false | S last=>
  scan (indicator_zero (valid_at xs k)) (scan_depth (length xs)) last =? 0 end.
Theorem frame_exact xs k : frame_bit xs k = framed k xs.
Proof.
  rewrite <- independent_framing; destruct xs as [|r xs]; [reflexivity|].
  unfold frame_bit; specialize (scan_inclusive (indicator_zero (valid_at (r::xs) k)) (length (r::xs)) (length xs) ltac:(simpl;lia)).
  cbn [length] in *; intros ->; apply eq_true_iff_eq; rewrite Nat.eqb_eq,bad_sum_zero.
  unfold parallel_frame; split.
  - intro H; assert (V := H 0 ltac:(lia)); unfold valid_at in V; cbn [Nat.eqb] in V.
    apply andb_true_iff in V as [B L]; unfold root_bit in B; destruct (header (r::xs) k 0); [|discriminate].
    rewrite B; cbn [andb]; apply forallb_forall; intros i I; apply in_seq in I.
    specialize (H i ltac:(simpl in I;lia)); unfold valid_at in H; destruct i; auto.
  - destruct (header (r::xs) k 0) eqn:E; [|discriminate]; rewrite andb_true_iff,forallb_forall; intros [F H] i I.
    assert (L : local_ok (r::xs) i = true) by (apply H;apply in_seq;simpl;lia).
    unfold valid_at,root_bit; rewrite E,F,L; destruct i;reflexivity.
Qed.

Definition result_code n := Publish Lane (match n with 0=>Const 0 | S last=>eqE (ReadAt LeftBank (Const last)) (Const 0) end).
Definition result_stage xs k := Stage 1
  (banks (scan (indicator_zero (valid_at xs k)) (scan_depth (length xs))) empty)
  (result_code (length xs)) (fun _=>Nat.b2n (frame_bit xs k)).
Lemma result_legal xs k : legal_stage (result_stage xs k).
Proof.
  unfold legal_stage,write_at; cbn [lanes inputs local output result_stage result_code execute eval];
    destruct xs; cbn [frame_bit length execute eval eqE calculate banks]; auto.
Qed.
Definition frame_stages xs k := stages xs k ++ [result_stage xs k].
Definition body_budget := budget (program_for 0 raw).
Lemma constant_budget n k : budget (program_for n k) = body_budget.
Proof. destruct k; reflexivity. Qed.
Theorem frame_schedule xs k :
  let n := length xs in let ss := frame_stages xs k in
  Forall legal_stage ss /\ frame_bit xs k = framed k xs /\
  work ss <= n*(body_budget + 16*scan_depth n)+7 /\ span ss <= body_budget+16*scan_depth n+7.
Proof.
  cbn zeta; split.
  - unfold frame_stages,stages; apply Forall_app; split; [constructor; [apply lane_legal|apply scan_stages_legal]|constructor; [apply result_legal|constructor]].
  - split; [apply frame_exact|].
    pose proof (stage_work_bound (lane_stage xs k)) as L; pose proof (stage_span_bound (lane_stage xs k)) as S0.
    cbn [lane_stage lanes local] in L,S0; rewrite constant_budget in L,S0.
    pose proof (stage_work_bound (result_stage xs k)) as R; pose proof (stage_span_bound (result_stage xs k)) as T.
    cbn [result_stage lanes local] in R,T.
    assert (B : budget (result_code (length xs)) <= 7) by (destruct xs; reflexivity || (simpl;lia)).
    pose proof (scan_costs (indicator_zero (valid_at xs k)) (length xs) (scan_depth (length xs))).
    unfold frame_stages,stages; rewrite work_app, span_app.
    set (pass := scan_stages (indicator_zero (valid_at xs k)) (length xs) (scan_depth (length xs))) in *.
    cbn [work span fold_right]; fold (work pass) (span pass); nia.
Qed.
