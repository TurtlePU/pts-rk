From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From Equations Require Import Equations.
Import ListNotations.

(** Balanced lane trees; addresses are read from the root, as in the
    swap and zip equations. All data at a leaf are preserved. *)
Inductive bank (A : Type) : nat -> Type :=
| lane : A -> bank A 0
| fork {h} : bank A h -> bank A h -> bank A (S h).
Arguments lane {_} _.
Arguments fork {_ _} _ _.

Definition left_bank {A h} (t : bank A (S h)) := match t with fork l _ => l end.
Definition right_bank {A h} (t : bank A (S h)) := match t with fork _ r => r end.
Definition datum {A} (t : bank A 0) := match t with lane a => a end.

Fixpoint fetch {A h} (t : bank A h) (addr : list bool) : option A :=
  match t,addr with
  | lane a,[] => Some a
  | fork l r,b::rest => if b then fetch r rest else fetch l rest
  | _,_ => None end.

Fixpoint toggle d (addr : list bool) :=
  match d,addr with 0,b::tl => negb b::tl | S k,b::tl => b::toggle k tl | _,[] => [] end.
Fixpoint swap {A h} (t : bank A h) d : bank A h :=
  match t with
  | lane a => lane a
  | fork l r => match d with 0 => fork r l | S k => fork (swap l k) (swap r k) end end.

Theorem swap_partner {A h} (t : bank A h) : forall d addr,
  fetch (swap t d) addr = fetch t (toggle d addr).
Proof.
  induction t; intros [|k] [|[|] tl]; simpl; auto.
Qed.

Fixpoint zip {A B h} (t : bank A h) : bank B h -> bank (A*B) h :=
  match t in bank _ k return bank B k -> bank (A*B) k with
  | lane x => fun u => lane (x,datum u)
  | fork l r => fun u => fork (zip l (left_bank u)) (zip r (right_bank u))
  end.

Lemma fetch_zip {A B h} (t : bank A h) : forall (u : bank B h) addr,
  fetch (zip t u) addr = match fetch t addr,fetch u addr with
  | Some x,Some y => Some (x,y) | _,_ => None end.
Proof.
  induction t; intros u; dependent elimination u; intros [|[|] tl]; simpl; auto.
Qed.

Definition exchange {A h} (t : bank A h) d := zip t (swap t d).
Theorem exchange_exact {A h} (t : bank A h) d addr :
  fetch (exchange t d) addr = match fetch t addr,fetch t (toggle d addr) with
  | Some x,Some y => Some (x,y) | _,_ => None end.
Proof. unfold exchange; now rewrite fetch_zip, swap_partner. Qed.

(** The two inspectors in the fork case of zip: the first receives the
    left input fork, and the waiting state then receives the other fork.
    At a leaf the two inspectors expose the two unchanged record roots. *)
Inductive zip_stage {A B} : forall h, bank A h -> bank B h -> bank (A*B) h ->
    nat -> nat -> Prop :=
| zip_leaf x y : zip_stage 0 (lane x) (lane y) (lane (x,y)) 2 2
| zip_forks h l r u v a b wl wr dl dr :
    zip_stage h l u a wl dl -> zip_stage h r v b wr dr ->
    zip_stage (S h) (fork l r) (fork u v) (fork a b)
      (2+wl+wr) (2+Nat.max dl dr).

Theorem zip_cost {A B h} (t : bank A h) : forall u : bank B h,
  zip_stage h t u (zip t u) (2*(2^(S h)-1)) (2*S h).
Proof.
  induction t as [x|h l IHt1 r IHt2]; intros u.
  - dependent elimination u; constructor.
  - dependent elimination u as [fork u1 u2]; simpl zip.
    specialize (IHt1 u1); specialize (IHt2 u2).
    pose proof (zip_forks _ _ _ _ _ _ _ _ _ _ _ IHt1 IHt2) as H.
    rewrite Nat.max_id in H. rename h0 into h.
    replace (2 * S (S h)) with (2 + 2*S h) by lia.
    replace (2*(2^S (S h)-1)) with (2+2*(2^S h-1)+2*(2^S h-1)) by
      (simpl; pose proof (Nat.pow_nonzero 2 h ltac:(lia)); lia).
    exact H.
Qed.
