(** Native semantics of the bounded witness blocks in the frozen proof
    predicate.  Witnesses range over arbitrary EA carriers. *)
From Hw Require Import Syntax Theories EARelationalSemantics
  EARelationalModelLaws EANativeCodingSyntax EANativeEvalTactics
  EAProofPredicateHilbertBindings.
Unset Implicit Arguments.

Fixpoint ehn_witnesses M k cap rho p : Prop := match k with
  | O => er_formula_denote M rho p
  | S j => exists x, er_order M x cap /\ ehn_witnesses M j cap (er_extend M x rho) p
  end.

Theorem ehn_exists_denote M (classic : forall P : Prop, ~~P -> P)
    (A : er_algebra M) k rho cap b p : er_term_denote M rho cap b ->
  (er_formula_denote M rho (eph_exists k cap p) <-> ehn_witnesses M k b rho p).
Proof.
  revert rho cap. induction k; intros rho cap Hcap; cbn [eph_exists ehn_witnesses];
    [reflexivity|].
  rewrite (enc_bounded_exists_denote M classic A rho cap _ b Hcap).
  setoid_rewrite (fun x => IHk (er_extend M x rho) (ren_term S cap) ltac:(enc_eval A)).
  reflexivity.
Qed.

Ltac ehn_eval A := cbn [eph_lift]; enc_eval A.

Print Assumptions ehn_exists_denote.
