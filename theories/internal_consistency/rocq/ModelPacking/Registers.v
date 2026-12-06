(** Reindex a named certificate under an extra leading prefix field. *)
From Stdlib Require Import Arith.PeanoNat.
From Uniform Require Import Language.
From Uniform Require Validation GroundLogic.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
Import FirstOrder FunctionalSyntax.

Fixpoint later_expr t := match t with
 | V i => V(S i) | N k=>N k | Next t=>Next(later_expr t)
 | Plus t u=>Plus(later_expr t)(later_expr u)
 | Times t u=>Times(later_expr t)(later_expr u) end.
Fixpoint later p := match p with
 | Eq t u=>Eq(later_expr t)(later_expr u) | Le t u=>Le(later_expr t)(later_expr u)
 | Bot=>Bot | Both a b=>Both(later a)(later b)
 | Either a b=>Either(later a)(later b) | Arr a b=>Arr(later a)(later b)
 | All i a=>All(S i)(later a) | Ex i a=>Ex(S i)(later a) end.
Lemma term_at {n} (e v:nat->term n) t (agree:forall i,e(S i)=v i):
 tm e(later_expr t)=tm v t.
Proof. induction t;cbn;congruence. Qed.
Lemma formula_at p : forall n (e v:nat->term n) (agree:forall i,e(S i)=v i),
 fm e(later p)=fm v p.
Proof.
 induction p;intros;cbn [later fm];f_equal;auto using term_at.
 all:apply IHp;intro idx;unfold up,set;cbn [Nat.eqb];destruct(idx=?i);congruence.
Qed.
Lemma numeric e v t (agree:forall i,e(S i)=v i):
 GroundLogic.value e(later_expr t)=GroundLogic.value v t.
Proof. induction t;cbn;congruence. Qed.
Lemma native p : forall e v (agree:forall i,e(S i)=v i),
 Validation.holds e(later p)<->Validation.holds v p.
Proof.
 induction p;intros;cbn [later Validation.holds];try now rewrite !(numeric _ v _ agree).
 - tauto.
 - rewrite (IHp1 _ v agree),(IHp2 _ v agree);reflexivity.
 - rewrite (IHp1 _ v agree),(IHp2 _ v agree);reflexivity.
 - rewrite (IHp1 _ v agree),(IHp2 _ v agree);reflexivity.
 - split;intros all j; specialize(all j);revert all;
   apply IHp;intro idx;unfold set;cbn [Nat.eqb];destruct(idx=?i);auto.
 - split;intros [j yes];exists j;revert yes;
   apply IHp;intro idx;unfold set;cbn [Nat.eqb];destruct(idx=?i);auto.
Qed.
