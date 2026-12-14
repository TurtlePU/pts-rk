(** Read the unchanged branch translation on the split structure. Only the
    two memberships and admissions used by this instance enter this lemma. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From UniformEmpty Require Carrier.
From HierarchyTest Require Graphs Language.
From RankCountermodel Require Import Split.
From RankCountermodel Require Certificate.
Import FirstOrder FunctionalSyntax.

Section Instance.
Variables (N r : nat) (cap : point).
Local Abbreviation empty := (canonical 0).
Local Abbreviation top := (canonical r).

Definition resident (x h : point) := forall m (rho:Fin m->point) (c u v:term m),
  eval N rho c=cap -> eval N rho u=x -> eval N rho v=h ->
  sat N rho (Graphs.admitted (Carrier.segment c) u v).

Lemma rejects (h0:resident empty empty) (ha:resident ghost top)
 (high:0<r)
 (missing:forall m (rho:Fin m->point) (x h y k:term m),
    eval N rho y=ghost -> eval N rho k=top -> ~sat N rho (Graphs.member x h y k))
 {n} (rho:Fin n->point) (t:term n) (size:eval N rho t=cap) :
 ~sat N rho (Language.sentence (Carrier.segment t) Certificate.claim).
Proof.
 intro law.
 specialize (law empty empty).
 assert (vb : sat N (fin_match empty (fin_match empty rho))
  (Graphs.admitted (Carrier.segment (trename fsucc (trename fsucc t)))
   (variable (fsucc fzero)) (variable fzero))).
 { apply h0;[rewrite !lift;exact size|reflexivity|reflexivity]. }
 specialize (law vb ghost top).
 assert (va : sat N (fin_match top (fin_match ghost (fin_match empty (fin_match empty rho))))
  (Graphs.admitted (Carrier.segment (trename fsucc (trename fsucc (trename fsucc (trename fsucc t)))))
    (variable (fsucc fzero))(variable fzero))).
 { apply ha;[rewrite !lift;exact size|reflexivity|reflexivity]. }
 specialize (law va).
 apply law. intros forward reverse.
 assert (entry : sat N (fin_match top (fin_match ghost (fin_match empty (fin_match empty rho))))
   (Graphs.member (variable(fsucc(fsucc(fsucc fzero)))) (variable(fsucc(fsucc fzero)))
    (variable fzero)(variable fzero))).
 { split;[split;[exact (Nat.le_0_l r)|change (Some 0 <> Some r);intros [= E];lia]|left;reflexivity]. }
 specialize (forward entry). apply forward. intros z rz ok and_pair.
 apply and_pair. intro in_a.
 exfalso. refine (missing _ _ _ _ _ _ _ _ in_a);reflexivity.
Qed.
End Instance.
Print Assumptions rejects.
