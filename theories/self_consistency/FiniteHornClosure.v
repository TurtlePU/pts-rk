(** A finite, executable Horn closure with shared conclusions. The input is
    an explicit list of ground rules, not an oracle. One entry per conclusion
    suffices; saturation has a polynomial constructor/word-operation bound.
    Instantiating this with ALL bounded auxiliary fields is a separate duty. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
Import ListNotations.
Module FiniteHornClosure.
Record rule := Rule { conclusion : nat; premises : list nat }.
Definition enabled r xs:=forallb (fun x=>existsb (Nat.eqb x) xs) (premises r).
Definition add r xs:=if existsb (Nat.eqb (conclusion r)) xs then xs
  else if enabled r xs then conclusion r::xs else xs.
Fixpoint scan rs xs:=match rs with []=>xs|r::rs=>scan rs (add r xs) end.
Fixpoint iterate k rs xs:=match k with 0=>xs|S k=>iterate k rs (scan rs xs) end.
Definition saturated rs xs:=forall r,In r rs -> enabled r xs=true -> In (conclusion r) xs.
Definition heads rs:=map conclusion rs.
Definition close rs:=iterate (S (length rs)) rs [].

Lemma member x xs : existsb (Nat.eqb x) xs=true <-> In x xs.
Proof. rewrite existsb_exists;split.
  - intros [y [HY E]];apply Nat.eqb_eq in E;subst;assumption.
  - intro H;exists x;split;[exact H|apply Nat.eqb_refl]. Qed.
Lemma enabled_spec r xs : enabled r xs=true <-> incl (premises r) xs.
Proof. unfold enabled;rewrite forallb_forall;split;intros H x HX;apply member,H,HX. Qed.
Lemma enabled_mono r xs ys : incl xs ys -> enabled r xs=true -> enabled r ys=true.
Proof. rewrite !enabled_spec;unfold incl;auto. Qed.
Lemma add_inflates r xs : incl xs (add r xs).
Proof. unfold add;destruct (existsb _ _),(enabled r xs);unfold incl;cbn;auto. Qed.
Lemma add_bounds r xs x : In x (add r xs) -> In x xs \/ x=conclusion r.
Proof. unfold add;destruct (existsb _ _),(enabled r xs);cbn;intuition congruence. Qed.
Lemma add_nodup r xs : NoDup xs -> NoDup (add r xs).
Proof. unfold add;destruct (existsb _ _) eqn:E;[trivial|];destruct (enabled r xs);[|trivial].
  intro H;constructor;[intro HM;apply member in HM;congruence|exact H]. Qed.
Lemma add_fires r xs : enabled r xs=true -> In (conclusion r) (add r xs).
Proof. intro H;unfold add;destruct (existsb _ _) eqn:E;[apply member,E|rewrite H;left;reflexivity]. Qed.
Lemma add_fixed r xs : In (conclusion r) xs -> add r xs=xs.
Proof. intro H;unfold add;apply member in H;rewrite H;reflexivity. Qed.
Lemma add_same r xs : enabled r xs=false -> add r xs=xs.
Proof. intro H;unfold add;rewrite H;destruct (existsb _ _);reflexivity. Qed.

Lemma scan_inflates rs : forall xs,incl xs (scan rs xs).
Proof. induction rs;cbn [scan];intros;[apply incl_refl|eapply incl_tran;[apply add_inflates|apply IHrs]]. Qed.
Lemma scan_bounds rs : forall xs x,In x (scan rs xs) -> In x xs \/ In x (heads rs).
Proof.
  induction rs as [|r rs IH];intros xs x H;[left;exact H|].
  cbn [scan] in H;destruct (IH _ _ H) as [HA|HR].
  - destruct (add_bounds _ _ _ HA) as [HX | ->];[left;exact HX|right;left;reflexivity].
  - right;right;exact HR.
Qed.
Lemma scan_nodup rs : forall xs,NoDup xs -> NoDup (scan rs xs).
Proof. induction rs;cbn [scan];auto using add_nodup. Qed.
Lemma scan_fires rs : forall xs r,In r rs -> enabled r xs=true -> In (conclusion r) (scan rs xs).
Proof.
  induction rs as [|s rs IH];cbn [scan];intros xs r HR HE;[contradiction|].
  destruct HR as [<-|HR].
  - apply scan_inflates,add_fires,HE.
  - apply IH;[exact HR|eapply enabled_mono;[apply add_inflates|exact HE]].
Qed.
Lemma scan_fixed rs : forall xs,saturated rs xs -> scan rs xs=xs.
Proof.
  induction rs as [|r rs IH];intros xs H;cbn [scan];[reflexivity|].
  assert (E:add r xs=xs).
  { destruct (enabled r xs) eqn:E;[apply add_fixed,H;[left;reflexivity|exact E]|apply add_same,E]. }
  rewrite E;apply IH;intros s HS;apply H;right;exact HS.
Qed.
Lemma scan_strict rs xs : NoDup xs -> ~saturated rs xs -> length xs<length (scan rs xs).
Proof.
  intros HN HS;pose proof (scan_inflates rs xs) as HI;pose proof (scan_nodup rs xs HN) as HO.
  assert (HL:length xs<=length (scan rs xs)) by (apply NoDup_incl_length;assumption).
  destruct (Nat.eq_dec (length xs) (length (scan rs xs))) as [E|NE];[|lia].
  exfalso;apply HS;intros r HR HE.
  assert (HB:incl (scan rs xs) xs).
  { apply NoDup_length_incl;[exact HN|lia|exact HI]. }
  apply HB,scan_fires;assumption.
Qed.
Lemma iterate_inflates k rs : forall xs,incl xs (iterate k rs xs).
Proof. induction k;cbn [iterate];intros;[apply incl_refl|eapply incl_tran;[apply scan_inflates|apply IHk]]. Qed.
Lemma iterate_nodup k rs : forall xs,NoDup xs -> NoDup (iterate k rs xs).
Proof. induction k;cbn [iterate];auto using scan_nodup. Qed.
Lemma iterate_bounds k rs : forall xs x,In x (iterate k rs xs) -> In x xs \/ In x (heads rs).
Proof.
  induction k;cbn [iterate];intros xs x H;[auto|].
  destruct (IHk _ _ H) as [HA|HA];[apply scan_bounds in HA;exact HA|auto].
Qed.
Lemma iterate_fixed k rs : forall xs,saturated rs xs -> iterate k rs xs=xs.
Proof. induction k;cbn [iterate];intros xs H;[reflexivity|rewrite scan_fixed by exact H;apply IHk,H]. Qed.
Lemma unsettled_growth k rs : forall xs,NoDup xs -> ~saturated rs (iterate k rs xs) ->
  length xs+k<=length (iterate k rs xs).
Proof.
  induction k;intros xs HN HS;cbn [iterate];[lia|].
  assert (HN':NoDup (scan rs xs)) by (apply scan_nodup,HN).
  pose proof (IHk _ HN' HS) as HI.
  assert (NS:~saturated rs xs).
  { intro H;apply HS;rewrite iterate_fixed by exact H;exact H. }
  pose proof (scan_strict rs xs HN NS);lia.
Qed.
Theorem closed rs : saturated rs (close rs).
Proof.
  unfold close;assert (HN:NoDup (iterate (S (length rs)) rs [])) by (apply iterate_nodup;constructor).
  assert (HI:incl (iterate (S (length rs)) rs []) (heads rs)).
  { intros x H;destruct (iterate_bounds _ _ _ _ H);[contradiction|assumption]. }
  pose proof (NoDup_incl_length HN HI) as HL;unfold heads in HL;rewrite map_length in HL.
  unfold saturated;intros r HR HE.
  destruct (in_dec Nat.eq_dec (conclusion r) (iterate (S (length rs)) rs [])) as [H|H];[exact H|].
  assert (NS:~saturated rs (iterate (S (length rs)) rs [])).
  { intro HX;apply H,HX;assumption. }
  pose proof (unsettled_growth (S (length rs)) rs [] (NoDup_nil _) NS);cbn [length] in *;lia.
Qed.
Theorem close_size rs : NoDup (close rs) /\ length (close rs)<=length rs /\ incl (close rs) (heads rs).
Proof.
  assert (HN:NoDup (close rs)) by (apply iterate_nodup;constructor).
  assert (HI:incl (close rs) (heads rs)).
  { intros x H;destruct (iterate_bounds _ _ _ _ H);[contradiction|assumption]. }
  split;[exact HN|split;[|exact HI]].
  pose proof (NoDup_incl_length HN HI);unfold heads in *;rewrite map_length in *;assumption.
Qed.

Inductive derived rs : nat->Prop :=
| by_rule r : In r rs -> (forall x,In x (premises r) -> derived rs x) -> derived rs (conclusion r).
Lemma scan_preserves rs (P:nat->Prop) :
  (forall r,In r rs -> Forall P (premises r) -> P (conclusion r)) ->
  forall xs,Forall P xs -> Forall P (scan rs xs).
Proof.
  induction rs as [|r rs IH];intros HR xs HX;cbn [scan];[exact HX|].
  apply IH;[intros s HS;apply HR;right;exact HS|].
  unfold add;destruct (existsb _ _);[exact HX|];destruct (enabled r xs) eqn:E;[|exact HX].
  constructor;[|exact HX];apply HR;[left;reflexivity|].
  apply Forall_forall;intros x HP;apply (proj1 (Forall_forall P xs) HX), (proj1 (enabled_spec _ _) E),HP.
Qed.
Lemma iterate_preserves k rs (P:nat->Prop) :
  (forall r,In r rs -> Forall P (premises r) -> P (conclusion r)) ->
  forall xs,Forall P xs -> Forall P (iterate k rs xs).
Proof. induction k;cbn [iterate];intros HR xs HX;[exact HX|apply IHk;[exact HR|apply scan_preserves;assumption]]. Qed.
Theorem close_sound rs : Forall (derived rs) (close rs).
Proof. apply iterate_preserves;[intros r HR HP;apply by_rule;[exact HR|apply Forall_forall,HP]|constructor]. Qed.
Theorem close_complete rs x : derived rs x -> In x (close rs).
Proof.
  intro H;induction H as [r HR HP IH].
  apply closed;[exact HR|apply enabled_spec].
  exact IH.
Qed.
End FiniteHornClosure.
Print Assumptions FiniteHornClosure.closed.
Print Assumptions FiniteHornClosure.close_size.
Print Assumptions FiniteHornClosure.close_sound.
Print Assumptions FiniteHornClosure.close_complete.
