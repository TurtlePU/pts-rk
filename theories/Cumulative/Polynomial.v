From Stdlib Require Import PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk.PTS Require Import SN.
From PTSrk.Cumulative Require Export Effects Arity.
From PTSrk.Cumulative Require Import Normalization Heads Canonicity.

Module BySort (Law : SortLaw).
Module Effect := Effects.BySort Law.
Module Norm := Normalization.BySort Law.
Import Effect Effect.Count Effect.Count.Obs Effect.Count.Obs.View.Spec.
Local Existing Instance cumulative.
Local Existing Instance cumulative_total.

Inductive role (ar : nat) := local | successor | argument (v : Fin ar).
Arguments local {_}.
Arguments successor {_}.
Arguments argument {_} _.

Definition origin {ar n} (x : Fin n) (r : role ar) : plan ar n :=
  match r with
  | local => value (project x)
  | successor => mapping (offset_of (Some fzero) (number 1))
  | argument v => input v
  end.

Section LogicalRelation.
Context {ar : nat}.
Variable i : Fin ar -> nat.
Variable j : nat.
Variable mask : Fin ar -> bool.
Hypothesis le : forall v, i v <= j.

Record sample {n} (G : Ctx nat n) (labels : Fin n -> role ar) m
              (d : Fin n -> nat) (r : Fin n -> obj) : Prop := {
  admissible : pattern mask (visible i j m);
  typed : fits G (probe j) r;
  meaning : forall x,
    match labels x with
    | local => tracks j (replace r (G !! x)) (r x) (d x)
    | successor => replace r (G !! x) =ᵝ endo X /\ r x =ᵝ next
    | argument v => replace r (G !! x) =ᵝ numeral_type (i v) /\ r x =ᵝ literal (i v) (m v)
    end
}.

Lemma push_sample {n} (G : Ctx nat n) labels m d r A u x :
  sample G labels m d r -> extended (probe j) u (replace r A) ->
  tracks j (replace r A) u x ->
  sample (G & A) (fin_match local labels) m (fin_match x d) (fin_match u r).
Proof.
  intros [pos good means] hu hx. constructor; [exact pos | |].
  - intro y. dependent elimination y as [fzero | fsucc y].
    + change (extended (probe j) u (replace (fin_match u r) (shift A))).
      unfold shift. rewrite replace_rename. exact hu.
    + change (extended (probe j) (r y) (replace (fin_match u r) (shift (G !! y)))).
      unfold shift. rewrite replace_rename. exact (good y).
  - intro y. dependent elimination y as [fzero | fsucc y].
    + change (tracks j (replace (fin_match u r) (shift A)) u x).
      unfold shift. rewrite replace_rename. exact hx.
    + cbn [index ctx_pred fin_match]. unfold shift. rewrite replace_rename. exact (means y).
Qed.

Lemma variable {n} (G : Ctx nat n) labels m d r x T :
  sample G labels m d r -> T =ᵝ (G !! x) ->
  explains i j m d (r x) (replace r T) (origin x (labels x)).
Proof.
  intros [_ _ means] e. pose proof (replace_equiv r _ _ e) as q.
  specialize (means x). destruct (labels x); cbn [origin explains].
  - unfold readout, project. cbn. rewrite Nat.add_0_r.
    eapply tracks_conv; [exact means | symmetry; exact q | reflexivity].
  - destruct means as [a b]. exists X, j. split; [lia |]. split.
    + exact (@typ_var nat cumulative _ (probe j) (fsucc (fsucc fzero))).
    + split; [eapply chain; eassumption |].
      intros u y hu hy. change (tracks j X (r x $ u) (y+1)).
      rewrite Nat.add_1_r. apply rigid_track; [reflexivity |].
      transitivity (next $ u); [apply app_congr; exact b |].
      change (next $ u =ᵝ next $ count y). cong_simple.
      apply hy. apply done. reflexivity.
  - destruct means as [a b]. split; [eapply chain; eassumption | exact b].
Qed.

Definition neutral_case n (t : Term nat n) :=
  forall G T (labels : Fin n -> role ar), @wf nat cumulative _ G ->
    extended G t T -> exists p,
    forall m d r, sample G labels m d r ->
      explains i j m d (replace r t) (replace r T) p.

Definition general_case n (t : Term nat n) :=
  forall G T (labels : Fin n -> role ar), @wf nat cumulative _ G ->
    extended G t T -> exists p,
    forall m d r, sample G labels m d r ->
      predicts j (visible i j m) d (replace r t) (replace r T) p.

(** A single induction handles the neutral spine and its arguments.
    Weak-head expansion uses subject reduction and stability of the
    observation under beta conversion. *)
Lemma analyze {n} (t : Term nat n) : SN t -> general_case n t.
Proof.
  intros h. apply sn_whr_snx with (P:=neutral_case)
    (P0:=general_case) (P1:=fun _ _ _ => True); try exact I; try assumption.
  - intros n0 s G T labels w ht.
    destruct (𝓤_inversion cumulative _ _ ht) as [l [_ e]].
    exists (value zero). intros m d r sample0.
    eapply sort_track. exact (replace_equiv r _ _ e).
  - intros n0 A B _ _ _ _ G T labels w ht.
    destruct (Π_inversion cumulative _ _ _ ht) as [a [b [l [_ [_ [_ e]]]]]].
    exists (value zero). intros m d r sample0.
    eapply sort_track. exact (replace_equiv r _ _ e).
  - intros n0 x G T labels w ht. exists (origin x (labels x)).
    intros m d r s. apply (variable G labels); [assumption |].
    exact (var_inversion cumulative _ _ ht).
  - intros n0 f u _ ihf _ ihu G T labels w ht.
    destruct (app_inversion cumulative _ _ _ ht) as [A [B [tf [tu e]]]].
    destruct (ihf G (Π A B) labels w tf) as [p hp].
    destruct (ihu G A labels w tu) as [a ha].
    exists (advance mask p a). intros m d r s.
    pose proof (replace_equiv r _ _ e) as q. rewrite replace_subst in q.
    eapply explains_apply; [exact le | exact (admissible _ _ _ _ _ s)
      | exact (instance_type G _ _ tu _ _ r (typed _ _ _ _ _ s))
      | exact q | exact (hp m d r s) | exact (ha m d r s)].
  - intros n0 u _ ih G T labels w ht.
    destruct (ih G T labels w ht) as [p hp].
    exists (predict p). intros m d r s. eapply explains_predicts. apply hp, s.
  - intros n0 A b _ _ _ ih G T labels w ht.
    destruct (λ_inversion cumulative _ _ _ ht) as [l [B [ta [tb e]]]].
    destruct (ih (G & A) B (fin_match local labels) (wf_cons l w ta) tb) as [p hp].
    exists (abstract_result p). intros m d r s.
    eapply predicts_conv; [|reflexivity |symmetry; exact (replace_equiv r _ _ e)].
    eapply predicts_lambda; [exact (instance_type _ _ _ ta _ _ r (typed _ _ _ _ _ s)) |].
    intros u x hu hx. rewrite !plug. exact (hp _ _ _ (push_sample _ _ _ _ _ A u x s hu hx)).
  - intros n0 u v step _ _ ih G T labels w ht.
    pose proof (reduction_weakening _ _ step) as uv.
    destruct (ih G T labels w
      (@subject_reduction nat _ _ cumulative cumulative_total _ _ _ ht w uv)) as [p hp].
    exists p. intros m d r s. eapply predicts_conv; [exact (hp m d r s)
      | symmetry; apply eq_in, replace_step, uv | reflexivity].
  - intros. exact I.
  - intros. exact I.
Qed.
End LogicalRelation.

(** Open the program at distinct free numeral variables, then at X,s,z.
    The input tuple is ordered by de Bruijn position, last argument first. *)
Definition room {k} (i : Fin k -> nat) j :=
  declarations i & 𝓤 j & endo (var fzero) & var (fsucc fzero).
Definition roles k : Fin (S (S (S k))) -> role k :=
  fin_match local (fin_match successor (fin_match local argument)).
Definition subst_inputs {k} (i m : Fin k -> nat) : Fin (S (S (S k))) -> obj :=
  fin_match seed (fin_match next (fin_match X (inputs i m))).
Definition at_vars {k} (f : Term nat 0) : Term nat k :=
  supply (closed f) (fun x => var x).
Definition open_program {k} (f : Term nat 0) : Term nat (S (S (S k))) :=
  shift (shift (shift (at_vars f))) $ var (fsucc (fsucc fzero)) $
    var (fsucc fzero) $ var fzero.

Lemma initial_sample {k} (i : Fin k -> nat) j mask m :
  pattern mask (visible i j m) ->
  sample i j mask (room i j) (roles k) m (fun _ => 0) (subst_inputs i m).
Proof.
  intro pos. constructor; [assumption | |].
  - intro x. dependent elimination x as [fzero | fsucc x].
    + exact (@typ_var nat cumulative _ (probe j) fzero).
    + dependent elimination x as [fzero | fsucc x].
      * exact (@typ_var nat cumulative _ (probe j) (fsucc fzero)).
      * dependent elimination x as [fzero | fsucc x].
        -- exact (@typ_var nat cumulative _ (probe j) (fsucc (fsucc fzero))).
        -- change (extended (probe j) (literal (i x) (m x))
             (replace (subst_inputs i m) (shift (shift (shift (declarations i !! x)))))).
           rewrite declaration. apply embed, literal_typed.
  - intro x. dependent elimination x as [fzero | fsucc x].
    + apply rigid_track; reflexivity.
    + dependent elimination x as [fzero | fsucc x].
      * split; reflexivity.
      * dependent elimination x as [fzero | fsucc x].
        -- apply (sort_track j (𝓤 j) X 0 j); reflexivity.
        -- split; [|reflexivity].
           change (replace (subst_inputs i m) (shift (shift (shift (declarations i !! x))))
                     =ᵝ numeral_type (i x)).
           rewrite declaration. reflexivity.
Qed.

Lemma room_wf {k} (i : Fin k -> nat) j : @wf nat cumulative _ (room i j).
Proof.
  apply wf_cons with (ℓ:=j); [|lookup_var].
  apply wf_cons with (ℓ:=S j).
  - apply wf_cons with (ℓ:=0); [|apply typ_𝓤; apply Law.ground].
    induction k as [|k ih]; [constructor |].
    eapply wf_cons with (ℓ:=S (S (i fzero))); [apply ih |apply embed, numeral_formed].
  - eapply typ_Π with (ℓₜ:=j) (ℓᵤ:=j); [lookup_var | lookup_var |].
    change (Nat.max (S j) j <= S j). lia.
Qed.

Lemma open_typed {k} (i : Fin k -> nat) j f : extended ε f (signature i j) ->
  extended (room i j) (@open_program k f) (var (fsucc (fsucc fzero))).
Proof.
  intro h.
  assert (lift : extended (declarations i) (closed f) (closed (signature i j))).
  { apply instance_type with (G:=ε); [exact h | intro x; dependent elimination x]. }
  assert (args : forall x, extended (declarations i) (var x) (numeral_type (i x))).
  { intro x. rewrite <- (declaration i x). apply typ_var. }
  pose proof (supply_typed cumulative _ i _ _ (numeral_type j) lift args) as op.
  change (extended (declarations i) (at_vars f) (numeral_type j)) in op.
  pose proof (@weakening nat _ _ cumulative _ _ (𝓤 j) op) as a.
  pose proof (@weakening nat _ _ cumulative _ _ (endo (var fzero)) a) as b.
  pose proof (@weakening nat _ _ cumulative _ _ (var (fsucc fzero)) b) as c.
  pose (G := room i j).
  pose (A := @var nat (S (S (S k))) (fsucc (fsucc fzero))).
  pose proof (@typ_app nat cumulative _ G _ (church_family (var fzero))
    _ (𝓤 j) c (@typ_var nat cumulative _ G (fsucc (fsucc fzero)))) as q.
  pose proof (@typ_app nat cumulative _ G _ (shift (endo A))
    _ (endo A) q (@typ_var nat cumulative _ G (fsucc fzero))) as r.
  exact (@typ_app nat cumulative _ G _ (shift A) _ A r (@typ_var nat cumulative _ G fzero)).
Qed.

Lemma open_instance {k} (i m : Fin k -> nat) f :
  replace (subst_inputs i m) (open_program f) =
    supply (closed f) (inputs i m) $ X $ next $ seed.
Proof.
  unfold open_program, at_vars, shift. cbn [replace].
  rewrite !replace_rename, supply_replace, closed_subst. reflexivity.
Qed.

Theorem count_tuple {k} (i : Fin k -> nat) j f :
  (forall v, i v <= j) -> extended ε f (signature i j) ->
  forall mask, exists p, forall m, pattern mask (visible i j m) ->
    supply (closed f) (inputs i m) $ X $ next $ seed =ᵝ count (evaluate p (visible i j m)).
Proof.
  intros ij hf mask. pose proof (open_typed i j f hf) as h.
  pose proof (room_wf i j) as w.
  destruct (analyze i j mask ij _ (Norm.main_lemma _ _ _ w h) _ _ (roles k) w h) as [p hp].
  exists (amount (fst p)). intros m pos.
  destruct (hp _ _ _ (initial_sample i j mask m pos)) as [hv _].
  rewrite open_instance in hv.
  assert (low : small j X).
  { eapply known_small with (r:=j); [lia |].
    exact (@typ_var nat cumulative _ (probe j) (fsucc (fsucc fzero))). }
  specialize (hv low _ (done _ _ _ (rtc_refl _ _))).
  unfold readout in hv. destruct (base (fst p)); exact hv.
Qed.

Lemma count_unique a b : count a =ᵝ count b -> a = b.
Proof.
  revert b. induction a; intros [|b] e; try reflexivity.
  - exfalso. apply def_equiv_prop in e as [w [x y]]. apply var_reduct in x as ->.
    apply var_app_path in y as [u [bad _]]. discriminate.
  - exfalso. apply def_equiv_prop in e as [w [x y]]. apply var_reduct in y as ->.
    apply var_app_path in x as [u [bad _]]. discriminate.
  - f_equal. apply IHa. eapply var_app_inj. exact e.
Qed.

Theorem tuple_bound {k} (i : Fin k -> nat) j h :
  (forall v, i v <= j) -> Arity.represents cumulative i j h -> by_pattern i j h.
Proof.
  intros ij [f [tf runs]] mask. destruct (count_tuple i j f ij tf mask) as [p hp].
  exists p. intros m pos. apply count_unique.
  pose proof (replace_equiv (@empty_env 3) _ _ (runs m)) as e.
  rewrite supply_replace, literal_subst in e.
  assert (prepared : supply (closed f) (inputs i m) =ᵝ @literal 3 j (h m)).
  { etransitivity; [|exact e]. apply equal_beta, supply_ext.
    intro x. unfold inputs. symmetry. apply literal_subst. }
  eapply chain; [|exact (hp m pos)]. symmetry.
  transitivity (literal j (h m) $ X $ next $ seed).
  - apply app_congr, app_congr, app_congr. exact prepared.
  - apply def_equiv_prop. exists (count (h m)).
    split; [apply literal_iterates | constructor].
Qed.

(** The original unary interface is recovered by the single positive
    branch (or the invisible coordinate if the output rank is higher). *)
Definition transform i j : Term nat 0 := arrow (numeral_type i) (numeral_type j).
Definition closed_into_probe := @empty_env 3.

Lemma closed_literal j m :
  replace closed_into_probe (literal j m) = literal j m.
Proof. apply literal_subst. Qed.

Theorem count_program i j f : i <= j -> extended ε f (transform i j) ->
  exists p, forall m, 0 < m \/ i < j ->
    replace closed_into_probe f $ literal i m $ X $ next $ seed =ᵝ
      count (eval p (clock i j m)).
Proof.
  intros ij hf.
  destruct (count_tuple (fun _ : Fin 1 => i) j f (fun _ => ij) hf
    (fun _ => Nat.eqb i j)) as [p hp].
  exists (diagonal p). intros m hm. rewrite <- eval_diagonal.
  apply (hp (fun _ => m)). intro v. unfold visible, clock.
  destruct (Nat.eqb i j) eqn:e; [|reflexivity].
  apply Nat.eqb_eq in e. destruct m; [lia | reflexivity].
Qed.

Definition computes i j (f : Term nat 0) (h : nat -> nat) :=
  forall m, f $ literal i m =ᵝ literal j (h m).

Theorem polynomial_bound i j f h : i <= j -> extended ε f (transform i j) ->
  computes i j f h -> exists p, forall m, 0 < m \/ i < j -> h m = eval p (clock i j m).
Proof.
  intros ij tf runs. destruct (count_program i j f ij tf) as [p hp].
  exists p. intros m pos. apply count_unique.
  pose proof (replace_equiv closed_into_probe _ _ (runs m)) as e.
  cbn [replace] in e. rewrite !closed_literal in e.
  eapply chain; [|exact (hp m pos)]. symmetry.
  transitivity (literal j (h m) $ X $ next $ seed).
  - apply app_congr, app_congr, app_congr. exact e.
  - apply def_equiv_prop. exists (count (h m)).
    split; [apply literal_iterates | constructor].
Qed.
End BySort.

Include BySort GroundOnly.
Module Unrestricted := BySort AllSorts.

Print Assumptions count_program.
Print Assumptions polynomial_bound.
Print Assumptions tuple_bound.
Print Assumptions Unrestricted.tuple_bound.
