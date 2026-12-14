From Stdlib Require Import List.
From PTSrk.ExplicitPTS Require Import TheoremFile.
From PTSrk.Combinatory Require NativeCanonicity.
From PTSrk.MM0Compiler.Explicit Require Import ChainCuts.

(** Walking backwards from the named goal after a link is removed leaves
    a suffix whose first vertex has no seed. All later links remain valid. *)
Fixpoint no_seed p : Prop := match p with seed _ c => c=missing | edge prev _ _ => no_seed prev end.
Lemma missing_claim p : no_seed p -> In (claim 0 none) (statements p).
Proof. induction p as [a c|p IH b c]; cbn; intros H; [subst; now left|].
  apply in_app_iff; right; auto. Qed.
Lemma no_void types ts : Forall2 closed types ts -> ~In (claim 0 none) types.
Proof. induction 1; cbn; [auto|]. intros [E|J]; [subst x; exact (NativeCanonicity.NativeCanonicity.void_empty y H)|auto]. Qed.
Theorem gap_cannot_check {g} (F : file g) p : no_seed p -> matches F (statements p) -> ~checked_file F.
Proof.
  intros N M K. destruct (checked_subjects _ _ M K) as [ts [_ A]].
  exact (no_void _ _ A (missing_claim _ N)).
Qed.
Print Assumptions gap_cannot_check.
