(** Pay the schedule by bounding the component templates before substitution.
    This keeps conversion from expanding the substituted numerical expression. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From ManuscriptCutScope Require Board.
From ManuscriptCutTip Require Scoped.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticRawSubstitutionModelSyntax ArithmeticShiftEnvelopes.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation h:=ArithmeticTermTowerBounds.height.
Lemma substituted t f b (bound:forall i,h(f i)<=b):h(subst_term f t)<=h t+b.
Proof. induction t;cbn [h subst_term].
 - apply bound.
 - lia.
 - lia.
 - lia.
 - lia.
 - lia.
Qed.
Lemma compose_height (F:term->term) (sub:forall W f,subst_term f(F W)=F(subst_term f W)) t b c
 (outer:h(F(Var 0))<=b)(inner:h t<=c):h(F t)<=b+c.
Proof. pose proof(substituted (F(Var 0))(fun _=>t)c(fun _=>inner))as p;rewrite sub in p.
 exact(Nat.le_trans _ _ _ p((proj1(Nat.add_le_mono_r _ _ c))outer)). Qed.
Lemma stages:Board.stages<=1024.
Proof.
 assert(sw:h(Scoped.width(Var 0))<=128)by(vm_compute;lia).
 assert(cw:h(Board.width(Var 0))<=256).
 { change (S(S(Nat.max (h(Scoped.width(Var 0)))(h(Board.head(Var 0)))))<=256).
   assert(h(Board.head(Var 0))<=128)by(vm_compute;lia);lia. }
 apply Nat.max_lub.
 - apply Nat.le_trans with (m:=128+256);[|lia].
   apply(compose_height _ ArithmeticRawSubstitutionModelSyntax.target_subst _ 128 256);[vm_compute;lia|exact cw].
 - apply Nat.le_trans with (m:=128+128);[|lia].
   apply(compose_height _ ArithmeticShiftEnvelopes.limit_subst _ 128 128);[vm_compute;lia|exact sw].
Qed.
Theorem at_schedule G W b (room:derives G(Le(ArithmeticTermTowerBounds.iterate 1024 W)b)):
 derives G(Le(Board.price W)b).
Proof. eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone,stages|exact room]. Qed.
Print Assumptions at_schedule.
