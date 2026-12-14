(** Soundness for the negative primitive connectives of the Hw EA
    language. Stability is by formula recursion in the standard model. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Hw Require Import Syntax Hilbert Theories ArithmeticSemantics.
Unset Implicit Arguments.
Local Open Scope N_scope.
Lemma stable p : forall rho, ~~formula_denote rho p -> formula_denote rho p.
Proof.
 induction p;intros rho H;cbn [formula_denote] in *;try tauto.
 - destruct(N.eq_dec (term_denote rho t)(term_denote rho t0));tauto.
 - destruct(Nat.eqb n 0);[destruct(arithmetic_le_dec(term_denote rho t)(term_denote rho t0))|];tauto.
 - intro x;apply IHp2;tauto.
 - intro x;apply IHp;firstorder.
Qed.
Lemma conjunction rho p q : formula_denote rho(And p q) <-> formula_denote rho p /\ formula_denote rho q.
Proof.
 cbn;split;[intro h;split;apply stable;tauto|tauto].
Qed.
Lemma base i a b q (ok:ea_base_formula i a b=Some q):forall rho,formula_denote rho q.
Proof.
 destruct i as [|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]];try discriminate;inversion ok;subst q;clear ok;
 intro rho;cbn [formula_denote term_denote arithmetic_fn1 arithmetic_fn2 succ zero add mul one exp2 le Iff Or And];
 try solve[lia|nia|rewrite N.pow_succ_r by lia;lia].
 all:cbn [Nat.eqb];destruct(arithmetic_le_dec(term_denote rho a)(term_denote rho b));intuition lia.
Qed.

Lemma at_instance rho t p : formula_denote rho(subst0 t p) <->
 formula_denote(extend_valuation(term_denote rho t)rho)p.
Proof. unfold subst0;rewrite formula_denote_subst;apply formula_denote_ext;intros [|i];reflexivity. Qed.
Lemma induction_valid rho p : formula_denote rho(induction_formula p).
Proof.
 unfold induction_formula;cbn [formula_denote];rewrite conjunction,at_instance;intros [z s] x.
 induction x using N.peano_ind;[exact z|].
 specialize(s x IHx);apply formula_denote_subst in s.
 refine(proj1(formula_denote_ext _ _ p _) s);intros [|i];reflexivity.
Qed.
Lemma raw t p (ok:raw_axiom TEA t=Some p): forall rho,formula_denote rho p.
Proof.
 destruct t;cbn [raw_axiom guard is_ea is_h is_hfinite] in ok;try discriminate;
 try(injection ok as <-);intro rho.
 - cbn;tauto.
 - cbn;tauto.
 - cbn;intros f x;apply stable;tauto.
 - cbn;firstorder.
 - cbn;intros h x;apply formula_denote_ren;exact h.
 - cbn;intro all;apply at_instance,all.
 - reflexivity.
 - cbn;congruence.
 - cbn;congruence.
 - cbn;congruence.
 - cbn;tauto.
 - cbn;intros -> ->;tauto.
 - cbn;tauto.
 - eapply base;exact ok.
 - destruct(delta0b TEA p0);inversion ok;subst;apply induction_valid.
Qed.
Theorem sound p (h:Provable TEA p) : forall rho,formula_denote rho p.
Proof.
 induction h;intro rho.
 - unfold axiom_formula in H;destruct(raw_axiom TEA a) as [q|]eqn:eq;try discriminate.
   apply guard_some in H as [_ <-];exact(raw _ _ eq rho).
 - exact(IHh1 rho (IHh2 rho)).
 - intro x;apply IHh.
Qed.
Print Assumptions stable.
Print Assumptions sound.
