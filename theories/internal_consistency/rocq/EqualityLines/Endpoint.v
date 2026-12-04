(** Route the original checked tags, including elimination of rejected
    arities and identifiers by the HFinite signature check. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From HSepAdapter Require Graph.
From SelectedModel Require Certificate.
From Algebraic Require Lines Admission Domain.
From EqualityLines Require Rules.
Import FirstOrder FunctionalSyntax.
Module T:=Hw.Theories. Module H:=Hw.Syntax.
Definition algebraic tag := match tag with
 | T.LEqRefl _ | T.LEqEuclid _ _ _ | T.LFn1 _ _ _ | T.LFn2 _ _ _ _ _
 | T.LRel1 _ _ _ | T.LRel2 _ _ _ _ _ | T.LRel3 _ _ _ _ _ _ _ => true
 | _ => false end.
Local Lemma language t : T.term_wf T.THFinite t=T.term_wf T.TH t.
Proof. induction t;cbn;congruence. Qed.

Theorem accepted w tag p (family:algebraic tag=true)
 (ok:T.axiom_formula T.THFinite tag=Some p)(graph:Graph.valid w) : Lines.valid w p.
Proof.
 destruct tag;try discriminate family;unfold T.axiom_formula in ok;
 cbn [T.raw_axiom] in ok;apply T.guard_some in ok as [guard eqn];subst p;
 cbn [T.formula_wf T.term_wf T.fn1_ok T.fn2_ok T.rel1_ok T.rel2_ok T.rel3_ok H.Iff H.And] in guard;
 repeat rewrite andb_true_iff in guard;repeat rewrite language in guard;
 repeat match goal with h:_ /\ _ |- _ => destruct h end;try discriminate.
 - apply Rules.refl;assumption.
 - apply Rules.euclid;assumption.
 - assert (f=0) by (apply Nat.eqb_eq;assumption). subst f;apply Rules.function1;assumption.
 - assert (r=0) by (apply Nat.eqb_eq;assumption). subst r;apply Rules.relation2;assumption.
Qed.

Theorem selected {n} G (b:term n) xs (chosen:Admission.report G b xs) tag p
 (family:algebraic tag=true)(ok:T.axiom_formula T.THFinite tag=Some p) :
 Lines.valid (Domain.world G xs) p.
Proof. apply(accepted _ tag p family ok).
 exact(Graph.from_checked (w:=Domain.world G xs) (Certificate.table xs)
      eq_refl eq_refl eq_refl (Domain.checked G b xs chosen)).
Qed.
Print Assumptions accepted.
Print Assumptions selected.
