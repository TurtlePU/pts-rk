From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool NArith.NArith Lia.
From Hw Require Import Theories Hilbert EAInterpretation ArithmeticSemantics HFiniteMarginSemantics.
From EqualityPatterns Require Import Patterns ProofTable Standard Reflection.
From CutTransfer Require Ground Transfer.
Unset Implicit Arguments.
Local Open Scope nat_scope.
Lemma open_ea n q : forall base tuple, (forall i,tuple(n+i)=base i) ->
 predicate_arithmetic_denote base(hfm_prefix n q)->predicate_arithmetic_denote tuple q.
Proof.
 induction n as [|n ih];intros base tuple tail yes.
 - assert(ext:forall rho tau, (forall i,rho i=tau i)->(predicate_arithmetic_denote rho q <-> predicate_arithmetic_denote tau q)).
   { intros rho tau eq;rewrite <-!ea_superexp_translation_standard;apply formula_denote_ext,eq. }
   exact(proj1(ext _ _ ltac:(intro i;symmetry;exact(tail i)))yes).
 - apply(ih(extend_valuation(tuple n)base));[|apply yes].
   intros [|i];cbn;[now rewrite Nat.add_0_r|rewrite Nat.add_succ_r;apply(tail i)].
Qed.
Lemma on_cut n p (proved:Provable TEA(ea_superexp_translation(sentence n p)) \/
                        Provable TEA(ea_double_superexp_translation(sentence n p))) : decide n p=true.
Proof.
 apply forallb_forall;intros xs mem;apply standard.
 apply(open_ea n (code p) (fun i=>Ground.assignment xs (n+i)) (Ground.assignment xs));[reflexivity|].
 destruct proved as [one|two].
 - apply ea_superexp_translation_standard,Standard.sound,one.
 - apply ea_double_superexp_translation_standard,Standard.sound,two.
Qed.

Definition stages n p m := exists b,inhabited(Transfer.closed_at(Transfer.classifier(sentence n p)m b)).
Theorem single n p m (sc:scope n p) :
 Provable TEA(ea_superexp_translation(sentence n p)) <-> stages n p m.
Proof. unfold stages;rewrite stage_iff_test by assumption;split;
 [intro h;apply on_cut;now left|intro yes;exact(proj1(on_both_cuts _ _ sc yes))]. Qed.
Theorem double n p m (sc:scope n p) :
 Provable TEA(ea_double_superexp_translation(sentence n p)) <-> stages n p m.
Proof. unfold stages;rewrite stage_iff_test by assumption;split;
 [intro h;apply on_cut;now right|intro yes;exact(proj2(on_both_cuts _ _ sc yes))]. Qed.
Definition compile_either n p m (sc:scope n p)
 (proof:Provable TEA(ea_superexp_translation(sentence n p)) \/ Provable TEA(ea_double_superexp_translation(sentence n p))) :=
 all_large_stages n p m sc (on_cut n p proof).
Print Assumptions single.
Print Assumptions double.
Print Assumptions compile_either.
