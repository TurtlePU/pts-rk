From Stdlib Require Import Arith.PeanoNat Arith.Wf_nat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMParallelFrame RAMFrameLanes RAMParents PRAMScan PRAMProgram PRAMRows.
Import ListNotations.

(** Simultaneously follow 2^r parent links and add their edge weights.
    Ancestor and sum occupy separate arrays. Each new bank reads only the
    preceding round, allowing arbitrarily many concurrent readers. *)
Fixpoint jump (P : bank) r := match r with 0=>P | S q=>let old:=jump P q in fun i=>old (old i) end.
Fixpoint total (P W : bank) r := match r with 0=>W | S q=>
  let old:=total P W q in fun i=>old i+old (jump P q i) end.
Fixpoint steps (P : bank) k i := match k with 0=>i | S j=>steps P j (P i) end.
Fixpoint cost (P W : bank) k i := match k with 0=>0 | S j=>W i+cost P W j (P i) end.
Lemma steps_add P a : forall b i, steps P (a+b) i=steps P b (steps P a i).
Proof. induction a; simpl; auto. Qed.
Lemma cost_add P W a : forall b i, cost P W (a+b) i=cost P W a i+cost P W b (steps P a i).
Proof. induction a; cbn [Nat.add cost steps]; intros; [reflexivity|rewrite IHa;lia]. Qed.
Lemma jumping P r : forall i, jump P r i = steps P (2^r) i.
Proof. induction r; intros; [reflexivity|]; cbn [jump]; rewrite !IHr, Nat.pow_succ_r'; replace (2*2^r) with (2^r+2^r) by lia; rewrite steps_add;reflexivity. Qed.
Lemma totals P W r : forall i, total P W r i = cost P W (2^r) i.
Proof. induction r; intros; [cbn;lia|]; cbn [total]; rewrite !IHr, jumping, Nat.pow_succ_r'; replace (2*2^r) with (2^r+2^r) by lia; rewrite cost_add;reflexivity. Qed.

Inductive route (P W : bank) : nat -> nat -> nat -> nat -> Prop :=
| stationary r : P r=r -> W r=0 -> route P W r r 0 0
| upstream i r k v : route P W (P i) r k v -> route P W i r (S k) (W i+v).
Lemma stationary_cost P W r : P r=r -> W r=0 -> forall b, steps P b r=r /\ cost P W b r=0.
Proof. intros E Z b; induction b; cbn [steps cost]; rewrite ?E,?Z; intuition lia. Qed.
Lemma reached P W i r k v : route P W i r k v -> forall b, k<=b ->
  steps P b i=r /\ cost P W b i=v.
Proof.
  induction 1; intros b B; [now apply stationary_cost|].
  destruct b; [lia|]; specialize (IHroute b ltac:(lia)); cbn [steps cost]; intuition lia.
Qed.
Theorem ancestors_exact P W n i r k v : route P W i r k v -> k<=n ->
  jump P (scan_depth n) i=r /\ total P W (scan_depth n) i=v.
Proof. rewrite jumping,totals; intros; eapply reached;[eassumption|pose proof (covers n);lia]. Qed.

Definition jump_stage P n r := Stage n (banks (jump P r) empty)
  (Publish Lane (ReadAt LeftBank (ReadAt LeftBank Lane))) (jump P (S r)).
Definition sum_stage P W n r := Stage n (banks (jump P r) (total P W r))
  (Publish Lane (plusE (ReadAt RightBank Lane) (ReadAt RightBank (ReadAt LeftBank Lane)))) (total P W (S r)).
Lemma jump_legal P n r : legal_stage (jump_stage P n r).
Proof. split;intros;[split;[assumption|reflexivity]|assumption]. Qed.
Lemma sum_legal P W n r : legal_stage (sum_stage P W n r).
Proof. split;intros;[split;[assumption|reflexivity]|assumption]. Qed.
Fixpoint traversal P W n r := match r with 0=>[] | S j=>traversal P W n j++[jump_stage P n j;sum_stage P W n j] end.
Theorem traversal_bounds P W n r : Forall legal_stage (traversal P W n r) /\
  work (traversal P W n r)<=16*n*r /\ span (traversal P W n r)<=16*r.
Proof.
  induction r as [|r [L [A B]]]; [cbn;split;[constructor|lia]|].
  cbn [traversal]; rewrite Forall_app,work_app,span_app; split.
  - split;[exact L|constructor;[apply jump_legal|constructor;[apply sum_legal|constructor]]].
  - pose proof (stage_work_bound (jump_stage P n r)); pose proof (stage_span_bound (jump_stage P n r)).
    pose proof (stage_work_bound (sum_stage P W n r)); pose proof (stage_span_bound (sum_stage P W n r)).
    cbn [jump_stage sum_stage local lanes budget expression_bound plusE Nat.add] in H,H0,H1,H2.
    change (work (traversal P W n r)+(stage_work (jump_stage P n r)+(stage_work (sum_stage P W n r)+0)) <= 16*n*S r /\
      span (traversal P W n r)+(stage_span (jump_stage P n r)+(stage_span (sum_stage P W n r)+0))<=16*S r);nia.
Qed.

(** Which direct child is under a new local binder? The domain is child
    zero; the explicit lambda annotation and body share the extended
    scope. The application codomain occupies child one by itself. *)
Definition local_weight (t : tag) child first_end := match t with
  | rPi | rLam | ePi | eApp => child =? first_end
  | eLam => first_end <=? child | _=>false end.
Definition earlier_weight (t : tag) child parent := match t with
  | entry => child =? S parent | _=>false end.
Definition retains (t : tag) child (first_end second_end parent:nat) :=
  match t with ePi|eUse _=>true | eLam=>(child =? S parent) || (second_end <=? child)
  | eApp=>second_end <=? child | eCast=>child =? S parent | _=>false end.
Inductive field := binding | previous_entry | component.
Definition edge_attr a xs i :=
  let p:=parents xs i in if i =? 0 then 0 else
  match nth_error xs p with Some (Cell (Some t) _) =>
    let f:=ends xs (S p) in match a with
    | binding=>Nat.b2n (local_weight t i f)
    | previous_entry=>Nat.b2n (earlier_weight t i p)
    | component=>if retains t i f (ends xs f) p then p else i end
  | _=>match a with component=>i | _=>0 end end.
Definition attrE a p tag first f s :=
  let pick ids := fold_right (fun t rest=>Select (eqE tag (Const (opcode t))) (Const 1) rest) (Const 0) ids in
  match a with
  | binding=>Select (pick [rPi;rLam;ePi;eApp]) (eqE Lane f)
                 (Select (pick [eLam]) (negE (ltE Lane f)) (Const 0))
  | previous_entry=>Select (pick [entry]) (eqE Lane first) (Const 0)
  | component=>Select (pick [ePi;eUse 0]) p
               (Select (pick [eLam]) (Select (eqE Lane first) p (Select (ltE Lane s) Lane p))
               (Select (pick [eApp]) (Select (ltE Lane s) Lane p)
               (Select (pick [eCast]) (Select (eqE Lane first) p Lane) Lane))) end.

Definition safe_end n addr := Select (ltE addr (Const n)) (ReadAt RightBank (plusE (Const n) addr)) (Const 0).
Definition link_code a n :=
  let p:=ReadAt LeftBank Lane in let first:=plusE p (Const 1) in let f:=safe_end n first in
  Publish Lane (Select (eqE Lane (Const 0)) (Const 0) (attrE a p (ReadAt RightBank p) first f (safe_end n f))).
Lemma monotone_search xs k : forall A i, locate xs k A i<=A i.
Proof. induction k; intros; cbn [locate]; [lia|]; eapply Nat.le_trans; [apply IHk|]; unfold back; destruct (can_skip _ _ _ _);lia. Qed.
Lemma parent_in_range xs i : parents xs i <= i.
Proof. unfold parents; pose proof (monotone_search xs (scan_depth (length xs)) (fun j=>j) i);lia. Qed.

Definition link_inputs xs := banks (parents xs) (packed (length xs) (tags xs) (ends xs)).
Lemma safe_end_value xs addr i r : eval (link_inputs xs) i r (safe_end (length xs) addr) =
  ends xs (eval (link_inputs xs) i r addr).
Proof.
  unfold safe_end; cbn [eval ltE plusE calculate link_inputs banks].
  set (j:=eval _ _ _ addr); destruct (Nat.ltb_spec0 j (length xs)) as [L|G]; cbn [Nat.b2n Nat.eqb].
  - apply packed_right.
  - unfold ends; now rewrite (proj2 (nth_error_None xs j) ltac:(lia)).
Qed.
Definition link_stage xs a := Stage (length xs) (link_inputs xs) (link_code a (length xs)) (edge_attr a xs).
Definition attr_value (a:field) (ot:option tag) i p f s := match ot with
  | Some t=>match a with binding=>Nat.b2n (local_weight t i f)
    | previous_entry=>Nat.b2n (earlier_weight t i p)
    | component=>if retains t i f s p then p else i end
  | None=>match a with component=>i | _=>0 end end.
Definition opc ot:=match ot with Some t=>opcode t | None=>0 end.

Lemma attr_eval a ot i p f s ep et ef eu ev m r :
  eval m i r ep=p -> eval m i r et=opc ot -> eval m i r ef=S p ->
  eval m i r eu=f -> eval m i r ev=s ->
  eval m i r (attrE a ep et ef eu ev) = attr_value a ot i p f s.
Proof.
  intros P T F U V; destruct a,ot as [t|]; try destruct t; unfold attrE;
    cbn [eval eqE ltE negE calculate fold_right]; rewrite ?P,?T,?F,?U,?V;
    cbn [opc opcode Nat.eqb Nat.b2n attr_value local_weight earlier_weight retains];
    repeat match goal with
    | |- context[?a <? ?b] => destruct (Nat.ltb_spec0 a b)
    | |- context[?a <=? ?b] => destruct (Nat.leb_spec0 a b)
    | |- context[?a =? ?b] => destruct (Nat.eqb_spec a b)
    end; cbn [Nat.b2n Nat.eqb orb andb] in *; try lia; reflexivity.
Qed.

Lemma link_legal xs a : legal_stage (link_stage xs a).
Proof.
  split; intros; [split;[assumption|]|assumption].
  change (i<length xs) in H; cbn [link_stage output write_at local inputs link_code execute fst snd].
  destruct i as [|i]; [destruct a;reflexivity|].
  set (p:=parents xs (S i)); assert (P : p<length xs) by (unfold p;pose proof (parent_in_range xs (S i));lia).
  set (m:=link_inputs xs); set (r:=initialized); set (n:=length xs).
  change (edge_attr a xs (S i) = eval m (S i) r
    (attrE a (ReadAt LeftBank Lane) (ReadAt RightBank (ReadAt LeftBank Lane))
      (plusE (ReadAt LeftBank Lane) (Const 1)) (safe_end n (plusE (ReadAt LeftBank Lane) (Const 1)))
      (safe_end n (safe_end n (plusE (ReadAt LeftBank Lane) (Const 1)))))).
  set (ot:=match nth_error xs p with Some cell=> Framing.code cell | None=>None end).
  assert (T : eval m (S i) r (ReadAt RightBank (ReadAt LeftBank Lane)) = opc ot).
  { change (packed n (tags xs) (ends xs) p=opc ot); rewrite packed_left by exact P;
    unfold ot,tags; destruct (nth_error xs p) as [[[t|] stop]|];reflexivity. }
  assert (F : eval m (S i) r (plusE (ReadAt LeftBank Lane) (Const 1))=S p) by
    (change (p+1=S p);lia).
  assert (U : eval m (S i) r (safe_end n (plusE (ReadAt LeftBank Lane) (Const 1))) = ends xs (S p))
    by (unfold m,n;rewrite safe_end_value;f_equal;exact F).
  rewrite (attr_eval a ot (S i) p (ends xs (S p)) (ends xs (ends xs (S p)))
    (ReadAt LeftBank Lane) (ReadAt RightBank (ReadAt LeftBank Lane))
    (plusE (ReadAt LeftBank Lane) (Const 1)) (safe_end n (plusE (ReadAt LeftBank Lane) (Const 1)))
    (safe_end n (safe_end n (plusE (ReadAt LeftBank Lane) (Const 1)))) m r eq_refl T F U ltac:(unfold m,n;rewrite safe_end_value;f_equal;exact U)).
  unfold edge_attr; fold p; unfold ot; destruct (nth_error xs p) as [[[t|] stop]|];reflexivity.
Qed.

Lemma all_routes P W : P 0=0 -> W 0=0 -> (forall i, 0<i -> P i<i) ->
  forall i, exists k v, k<=i /\ route P W i 0 k v.
Proof.
  intros Z U D i; induction i as [i IH] using (well_founded_induction lt_wf).
  destruct i; [exists 0,0; split;[lia|constructor;assumption]|].
  pose proof (D (S i) ltac:(lia)) as B; destruct (IH _ B) as [k [v [K V]]].
  exists (S k),(W (S i)+v); split;[lia|now constructor].
Qed.
Definition levels a xs := total (parents xs) (edge_attr a xs) (scan_depth (length xs)).
Lemma parents_zero xs : parents xs 0=0.
Proof. pose proof (parent_in_range xs 0);lia. Qed.
Lemma parent_lt xs i : 0<i -> parents xs i<i.
Proof. intro I; unfold parents; pose proof (monotone_search xs (scan_depth (length xs)) (fun j=>j) i);lia. Qed.
Lemma level_zero xs a : levels a xs 0=0.
Proof.
  apply (proj2 (ancestors_exact _ _ (length xs) _ _ _ _ (stationary _ _ _ (parents_zero xs) eq_refl) ltac:(lia))).
Qed.
Lemma level_edge xs a i : 0<i<length xs ->
  levels a xs i = edge_attr a xs i + levels a xs (parents xs i).
Proof.
  intro I; pose proof (parent_lt xs i ltac:(lia)) as P.
  destruct (all_routes _ (edge_attr a xs) (parents_zero xs) eq_refl (parent_lt xs) (parents xs i)) as [k [v [B R]]].
  pose proof (proj2 (ancestors_exact _ _ (length xs) _ _ _ _ R ltac:(lia))) as V.
  pose proof (proj2 (ancestors_exact _ _ (length xs) _ _ _ _ (upstream _ _ i _ _ _ R) ltac:(lia))) as U.
  unfold levels; lia.
Qed.
Definition forest_stages xs a :=
  let n:=length xs in link_stage xs a::
    match a with component=>traversal (edge_attr a xs) (fun _=>0) n (scan_depth n)
      | _=>traversal (parents xs) (edge_attr a xs) n (scan_depth n) end.
Lemma link_budget xs a : budget (local (link_stage xs a)) <= 200.
Proof. change (budget (link_code a (length xs))<=200);destruct a; cbn [link_code attrE fold_right safe_end budget expression_bound plusE eqE ltE negE Nat.max Nat.add];lia. Qed.
Lemma forest_cost xs a : let n:=length xs in let r:=scan_depth n in
  Forall legal_stage (forest_stages xs a) /\ work (forest_stages xs a)<=n*(200+16*r) /\
  span (forest_stages xs a)<=200+16*r.
Proof.
  cbn zeta; pose proof (stage_work_bound (link_stage xs a)); pose proof (stage_span_bound (link_stage xs a)).
  pose proof (link_budget xs a); change (lanes (link_stage xs a)) with (length xs) in H.
  unfold forest_stages; destruct a;
    match goal with |- context[traversal ?p ?w ?n ?r] =>
      pose proof (traversal_bounds p w n r) as [L [W T]]; set (ss:=traversal p w n r) in * end;
    split; [constructor; auto using link_legal| |constructor; auto using link_legal| |constructor; auto using link_legal|];
    cbn [work span fold_right];fold (work ss) (span ss);nia.
Qed.
