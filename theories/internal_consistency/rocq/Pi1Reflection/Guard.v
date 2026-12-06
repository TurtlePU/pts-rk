(** Arithmetic reading of the four introductions in DirectRCodes.nGood.
    The parameter [allowed] specifies which unary predicates are available
    at the motive binder. This tests that binder, not a model of PTS typing. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith.
From Hw Require Import Theories Syntax ArithmeticSemantics HSetSemantics
 EARelationalSemantics EARelationalModelLaws EANativeInduction EANativeOrder
 EAAckermannNumerals EANativeFiniteSemantics.
From Pi1Reflection Require Obstruction.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Definition guarded M (allowed:(er_carrier M->Prop)->Prop) x :=
 forall P:er_carrier M->Prop, allowed P ->
 (forall z,er_zero M z->P z)->
 (forall a b,er_successor M a b->P a->P b)->
 (forall a b c,er_addition M a b c->P a->P b->P c)->
 (forall a b c,er_multiplication M a b c->P a->P b->P c)->P x.
Definition standard M x := exists k,eaa_index_value M k x.

Lemma binary_standard M (HM:er_model M) f a b c (legal:f=0 \/ f=1)
 (op:er_binary M f a b c):standard M a->standard M b->standard M c.
Proof.
 intros [i hi][j hj];pose(rho:=fun k:nat=>match k with 0=>a|_=>b end).
 pose(nu:=fun k:nat=>N.of_nat(match k with 0=>i|_=>j end)).
 assert(values:enfs_values M rho nu)by (intros [|k];unfold rho,nu;rewrite Nat2N.id;assumption).
 pose(t:=Fn2 f (Var 0)(Var 1)).
 assert(wf:term_wf TEA t=true)by(destruct legal as [->| ->];reflexivity).
 exists(N.to_nat(term_denote nu t));apply(proj1(enfs_term_denote M HM rho nu t c values wf)).
 exact(er_fn2_eval M rho f (Var 0)(Var 1)a b c
   (er_var_eval M (er_model_algebra M HM)rho 0)
   (er_var_eval M (er_model_algebra M HM)rho 1) op).
Qed.

Theorem powerset M (HM:er_model M) x:
 guarded M (fun _=>True) x <-> standard M x.
Proof.
 split.
 - intro good;apply(good(standard M)I).
   + intros z hz;now exists 0.
   + intros a b ab [k h];exists(S k);now exists a.
   + intros a b c op;exact(binary_standard M HM 0 a b c (or_introl eq_refl) op).
   + intros a b c op;exact(binary_standard M HM 1 a b c (or_intror eq_refl) op).
 - intros [k represented] P _ zero succ add mul;revert x represented.
   induction k as [|k ih];intros x h;[now apply zero|].
   destruct h as [u [old step]];exact(succ u x step (ih u old)).
Qed.

Theorem bounded_motives M (classic:h_classical)(HM:er_model M) x:
 guarded M (ean_bounded_definable M) x.
Proof. intros P allowed zero succ add mul;exact(ean_definable_induction M classic HM P allowed zero succ x). Qed.

Theorem outside M (classic:h_classical)(HM:er_model M) x (large:Obstruction.above_all M x):
 guarded M(ean_bounded_definable M)x /\ ~guarded M(fun _=>True)x.
Proof.
 split;[apply bounded_motives;assumption|]. intros g;destruct(proj1(powerset M HM x)g)as [k small].
 exact(proj2(large k x small)(ean_order_reflexive M classic HM x)).
Qed.
Print Assumptions powerset.
Print Assumptions bounded_motives.
Print Assumptions outside.
