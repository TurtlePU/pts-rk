From PTSrk Require Import Ranks.
From PTSrk.PTS Require Import Preservation SN.
Require Import PTSrk.Cumulative.Principal PTSrk.Cumulative.Checking
  PTSrk.Cumulative.Normalization PTSrk.Cumulative.Canonicity PTSrk.Cumulative.Separation.

(** Independent ascriptions expose both PTS specifications and the original
    annotated typing and reduction relations at the public endpoints. *)
Definition raised : Sort_sig nat :=
  {| axiom := fun _ j => j = 0;
     rule := fun a b c => PeanoNat.Nat.max (S a) b <= c |}.

Definition normalization {n} (Γ : Ctx nat n) (t T : Term nat n) :
  @wf nat raised n Γ -> @typ nat raised n Γ t T -> @sn nat n t :=
  Normalization.strong_normalization Γ t T.

Definition consistency (j : nat) (t : Term nat 0) :
  ~ @typ nat raised 0 ε t (Π (𝓤 j) (var fzero)) :=
  Canonicity.bottom_empty j t.

Definition separation :
  @typ nat RankSorts 0 ε Separation.claim (𝓤 2) /\
  (exists t : Term nat 0, @typ nat raised 0 ε t Separation.claim) /\
  ~ (exists t : Term nat 0, @typ nat RankSorts 0 ε t Separation.claim) :=
  Separation.strict_inhabitation.

Print Assumptions normalization.
Print Assumptions consistency.
Print Assumptions separation.

From Stdlib Require Import PeanoNat.
From PTSrk.Cumulative Require ExactRank.

(** Closed ordinary Church inputs and outputs, with full β-conversion
    and the exact five constructors of the underlying PTS. *)
Definition church (j : nat) : Term nat 0 :=
  Π (𝓤 j) (Π (Π (var fzero) (var (fsucc fzero)))
    (Π (var (fsucc fzero)) (var (fsucc (fsucc fzero))))).
Definition represented (sig : Sort_sig nat) i j (h : nat -> nat) :=
  exists f : Term nat 0, @typ nat sig 0 ε f (Π (church i) (shift (church j))) /\
    forall m, f $ ChurchIteration.literal i m =ᵝ ChurchIteration.literal j (h m).

Definition polynomial h := exists p : Counts.poly, forall m, 0 < m -> h m = Counts.eval p m.
Definition classification j h :
  (represented raised j j h <-> polynomial h) /\
  (represented RankSorts j j h <-> polynomial h) := ExactRank.exact_rank j h.

Definition rank_gain i j h :
  i < j -> represented raised i j h -> forall m, h m = h 0 :=
  RankLimits.higher_output i j h.

Definition lower_bounds i j :
  (represented raised i j (fun n => n mod 2) -> j < i) /\
  (represented raised i j (fun n => n / 2) -> j < i) /\
  (represented raised i j (fun n => Nat.log2_up (S n)) -> j < i) :=
  conj (RankLimits.parity_needs_drop i j)
    (conj (RankLimits.half_needs_drop i j) (RankLimits.length_needs_drop i j)).

Definition upper_bounds j :
  represented RankSorts (S j) j (fun n => n mod 2) /\
  represented RankSorts (S j) j (fun n => n / 2) :=
  conj (proj1 (TwoSlots.one_drop j)) (proj1 (proj2 (TwoSlots.one_drop j))).

Print Assumptions classification.
Print Assumptions rank_gain.
Print Assumptions lower_bounds.
Print Assumptions upper_bounds.
