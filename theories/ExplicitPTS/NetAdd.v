From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetShift.
From PTSrk.ExplicitPTS Require PRAMScan.
Import ListNotations.
Fixpoint number bs :=
  match bs with [] => 0 | b::tl => Nat.b2n b+2*number tl end.
Fixpoint increment bs :=
  match bs with [] => [true] | false::bs => true::bs | true::bs => false::increment bs end.
Lemma increment_value bs : number (increment bs)=S (number bs).
Proof. induction bs as [|[|] tl IH]; cbn; lia. Qed.
Lemma inc_runs bs : exists v, completes (Active Increment (stream bs) []) v v
  [stream (increment bs)] /\ v<=S (length bs).
Proof.
  induction bs as [|[|] tl IH]; try solve [exists 1; split;
    [eapply next; [reflexivity|apply passive]|cbn;lia]].
  destruct IH as [v [V B]]; exists (S v); split; [|cbn;lia].
  eapply next; [reflexivity|]; eapply wrap_result; [exact V|reflexivity].
Qed.
Definition finish_sum (carry:bool) bs := if carry then increment bs else bs.
Fixpoint plus bs : list bool -> bool -> list bool :=
  match bs with [] => fun ds c => finish_sum c ds
  | b::tl => fun ds c => match ds with
    | [] => if c && b then false::increment tl else xorb c b :: tl
    | d::rest => xorb (xorb c b) d :: plus tl rest ((c&&b)||(d&&(c||b))) end end.
Lemma plus_value bs : forall ds c, number (plus bs ds c)=Nat.b2n c+number bs+number ds.
Proof.
  induction bs as [|b tl IH]; intros ds c.
  - destruct c; cbn [plus finish_sum Nat.b2n]; rewrite ?increment_value; cbn;lia.
  - destruct ds as [|d rest]; destruct b,c; cbn [plus andb orb xorb]; cbn [number Nat.b2n];
      rewrite ?increment_value,?IH; try destruct d; cbn;lia.
Qed.
Lemma add_runs bs : forall ds c, exists v,
  completes (Active (Plus c) (stream bs) [stream ds]) v v [stream (plus bs ds c)] /\
  v<=2*(length bs+length ds+1).
Proof.
  induction bs as [|b tl IH]; intros ds c.
  - destruct c.
    + destruct (inc_runs ds) as [v [V B]]. exists (S v); split;
      [eapply next; [reflexivity|exact V]|cbn;lia].
    + exists 1; split; [eapply next; [reflexivity|apply passive]|cbn;lia].
  - destruct ds as [|d rest].
    + destruct b,c; try solve [exists 2; split;
      [do 2 (eapply next; [reflexivity|]); apply passive|cbn;lia]].
      destruct (inc_runs tl) as [v [V B]]. exists (S (S v)); split; [|cbn;lia].
      do 2 (eapply next; [reflexivity|]); eapply wrap_result; [exact V|reflexivity].
    + destruct (IH rest ((c&&b)||(d&&(c||b)))) as [v [V B]].
      exists (S (S v)); split; [|cbn;lia].
      destruct b,c,d. all: do 2 (eapply next; [reflexivity|]); eapply wrap_result; [exact V|reflexivity].
Qed.

Inductive width_bound w : tree -> Prop :=
| word bs : length bs<=w -> width_bound w (Leaf (stream bs))
| branch l r : width_bound w l -> width_bound w r -> width_bound w (Fork l r).

Fixpoint decode t :=
  match t with Bit b tl => Nat.b2n b+2*decode tl | _ => 0 end.
Lemma decode_stream bs : decode (stream bs)=number bs.
Proof. induction bs; cbn; congruence. Qed.

Lemma combine_app {A B} (a : list A) (b : list B) xs ys : length a=length b ->
  combine (a++xs) (b++ys)=combine a b++combine xs ys.
Proof. revert b; induction a; intros [|y b] H; cbn in *; try lia; auto; f_equal; auto. Qed.

Lemma increment_length bs : length (increment bs)<=S (length bs).
Proof. induction bs as [|[|] tl IH]; cbn; lia. Qed.
Lemma plus_length xs : forall ys c, length (plus xs ys c)<=S (Nat.max (length xs) (length ys)).
Proof.
  induction xs as [|b xs IH]; intros ys c; [destruct c;cbn;auto using increment_length|].
  destruct ys as [|d tl].
  - destruct b,c; cbn; pose proof (increment_length xs);lia.
  - specialize (IH tl ((c&&b)||(d&&(c||b))));cbn in *;lia.
Qed.
Theorem add_bank h w a : regular h a -> width_bound w a -> forall b,
  regular h b -> width_bound w b -> exists out v,
  completes (Active AddMap a [b]) (2*S h+2*(w+w+1)) v [out] /\
  regular h out /\ width_bound (S w) out /\ map decode (words out) =
    map (fun p=>fst p+snd p) (combine (map decode (words a)) (map decode (words b))) /\
  v+2 <= (2*(w+w+1)+4)*2^h.
Proof.
  induction 1 as [x|h l r L Il R Ir]; intros A b Reg B.
  - inversion A; subst; inversion Reg; subst; inversion B; subst.
    match goal with |- context [Active AddMap (Leaf (stream ?xs)) [Leaf (stream ?ys)]] =>
      destruct (add_runs xs ys false) as [v [V Bv]];
      exists (Leaf (stream (plus xs ys false))),(S (S v)) end.
    split.
    + eapply wait with (d:=S (S v)); [|cbn;lia].
      do 2 (eapply next; [reflexivity|]); eapply wrap_result; [exact V|reflexivity].
    + split; [constructor|]. split.
      * constructor; eapply Nat.le_trans; [apply plus_length|lia].
      * cbn [words map combine fst snd]; rewrite !decode_stream, plus_value.
      split; [reflexivity|cbn [Nat.pow];lia].
  - inversion A; subst; inversion Reg as [|? x y Rx Ry]; subst; inversion B; subst.
    destruct (Il ltac:(assumption) x Rx ltac:(assumption)) as [u [v [V [Ru [Wu [Eu Bv]]]]]].
    destruct (Ir ltac:(assumption) y Ry ltac:(assumption)) as [t [z [Z [Rt [Wt [Et Bz]]]]]].
    exists (Fork u t),(S (S (v+z))); split.
    + replace (2*S (S h)+2*(w+w+1)) with (S (S (2*S h+2*(w+w+1)))) by lia.
      do 2 (eapply next; [reflexivity|]); eapply join_result; [exact V|exact Z|reflexivity].
    + split; [now constructor|]. split; [now constructor|]. split.
      * cbn [words]; rewrite !map_app.
        rewrite combine_app by (rewrite !length_map,(regular_length _ _ L),(regular_length _ _ Rx);reflexivity).
        now rewrite map_app, Eu,Et.
      * rewrite Nat.pow_succ_r';nia.
Qed.
