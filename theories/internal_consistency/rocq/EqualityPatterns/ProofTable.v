From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From Hw Require Import Syntax Hilbert Theories TheoryHilbertContext HFiniteMarginSemantics RelationalInterpretation.
From EqualityPatterns Require Import Patterns Logic Branches.
Unset Implicit Arguments.
Section Build.
Variable T:theory.
Local Abbreviation D := (theory_context_derives T).
Lemma matrix G n xs p (atoms:represents T G xs n(fun i=>i)) (sc:scope n p):
 D G(lit(test xs p)(code p)).
Proof.
 induction p as [i j|p ih|p ih q iq];unfold scope in *;cbn [scoped code scoped_term] in sc.
 - apply andb_true_iff in sc as [l r]. apply atoms;now apply Nat.ltb_lt.
 - specialize(ih sc);cbn [test code]. destruct(test xs p);cbn [negb lit] in *;[|exact ih].
   apply deny;[apply language|]. eapply contra;[apply push;exact ih|apply top,language].
 - apply andb_true_iff in sc as [sp sq];specialize(ih sp);specialize(iq sq).
   cbn [test code]. destruct(test xs p), (test xs q);cbn [negb orb lit] in *.
   + apply theory_context_weaken;[apply language|exact iq].
   + apply deny;[cbn;rewrite !language;reflexivity|]. eapply contra;[eapply TC_mp;[apply top;cbn;rewrite !language;reflexivity|now apply push]|now apply push].
   + apply theory_context_weaken;[apply language|exact iq].
   + apply theory_context_deduction;[apply language|]. apply absurd;[apply language|].
     apply (contra T _ (code p));[apply top,language|now apply push].
Qed.
Theorem checked n p (sc:scope n p)(yes:decide n p=true) : Provable T(code p).
Proof.
 apply theory_context_empty_provable, (enumerate T n(fun i=>i));[apply language|].
 intros G xs mem prescribed. pose proof(matrix G n xs p prescribed sc)as q.
 rewrite (proj1(forallb_forall _ _)yes xs mem) in q;exact q.
Qed.
Lemma no_symbols I p : translate I(code p)=code p.
Proof. induction p;cbn;congruence. Qed.
Theorem guarded I (domain:formula_wf T(interp_domain I)=true) n p
 (sc:scope n p)(yes:decide n p=true) : Provable T(translate I(hfm_prefix n(code p))).
Proof.
 pose proof(checked n p sc yes)as root;clear sc yes;induction n.
 - cbn [hfm_prefix];rewrite no_symbols;exact root.
 - apply D_Gen. eapply D_MP;[refine(D_Ax (LK _ _) _)|exact IHn].
   unfold axiom_formula,guard;cbn [raw_axiom formula_wf];rewrite (provable_language IHn),domain;reflexivity.
Qed.
End Build.
Print Assumptions checked.
Print Assumptions guarded.
