(** Boolean equality patterns admit an effective converse at even one
    stage. Only classical rules *in the object calculus* are used here. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From Hw Require Import Syntax Hilbert Theories EAInterpretation HFiniteMarginSemantics
 HInterpretation SuperexponentialCut FullNATInterpretation CertifiedProofSearch.
From EqualityPatterns Require Import Patterns ProofTable Countertuple FiniteTruth.
From CutTransfer Require Ground Transfer.
Unset Implicit Arguments.
Definition sentence n p := hfm_prefix n (code p).

Theorem test_from_stage n p m b (sc:scope n p)
 (typed:Transfer.closed_at(Transfer.classifier(sentence n p)m b)) : decide n p=true.
Proof.
 destruct(decide n p)eqn:ans;[reflexivity|exfalso].
 destruct(@failed n p ans)as [xs [mem bad]].
 destruct(@row_size _ _ mem)as [len cap].
 assert (same:Ground.sentence xs(code p)=sentence n p) by (unfold Ground.sentence,sentence;now rewrite len).
 apply (@counterexample m xs p ltac:(now rewrite len) bad).
 rewrite same;apply (@every_level (sentence n p) m b typed).
Qed.
Theorem on_both_cuts n p (sc:scope n p)(yes:decide n p=true) :
 Provable TEA(ea_superexp_translation(sentence n p)) /\ Provable TEA(ea_double_superexp_translation(sentence n p)).
Proof.
 split;apply guarded;try assumption;
 [apply superexp_cut_formula_language|apply double_superexp_cut_language];reflexivity.
Qed.
Theorem reflect_stage n p m b (sc:scope n p)
 (typed:Transfer.closed_at(Transfer.classifier(sentence n p)m b)) :
 Provable TEA(ea_superexp_translation(sentence n p)) /\ Provable TEA(ea_double_superexp_translation(sentence n p)).
Proof. apply(on_both_cuts n p sc);exact(test_from_stage n p m b sc typed). Qed.
Definition all_large_stages n p m (sc:scope n p)(yes:decide n p=true) :
 Transfer.family(full_nat_translation m(sentence n p)).
Proof.
 assert (proof:Provable TH(full_nat_translation m(sentence n p))) by
  (apply guarded;[apply h_nat_minus_template_language|exact sc|exact yes]).
 pose(cert:=certified_single_proof proof).
 exact(@Transfer.from_certificate (certificate cert) _ (certificate_ok cert)).
Defined.
Theorem stage_iff_test n p m (sc:scope n p) :
 (exists b,inhabited(Transfer.closed_at(Transfer.classifier(sentence n p)m b))) <-> decide n p=true.
Proof.
 split;[intros [b [w]];exact(test_from_stage n p m b sc w)|].
 intro yes;destruct(all_large_stages n p m sc yes)as [b use];exists b;constructor;apply use;lia.
Qed.
Print Assumptions test_from_stage.
Print Assumptions reflect_stage.
Print Assumptions all_large_stages.
Print Assumptions stage_iff_test.
