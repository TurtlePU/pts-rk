(** Characterize universal single inequalities at either cut and at the
    canonical diagram classifier. A failed inequality needs just 0 and 1. *)
From Stdlib Require Import Arith.PeanoNat Lists.List NArith.NArith Bool.Bool Lia.
From Hw Require Import Theories Syntax Hilbert TheoryHilbertContext EAInterpretation
 ArithmeticSemantics SuperexponentialCut HInterpretation HFiniteMarginSemantics
 RelationalInterpretation FullNATInterpretation CertifiedProofSearch.
From EqualityPatterns Require Standard Equivalence FiniteTruth.
From CutTransfer Require Ground Transfer.
From FiniteArithmetic Require Quantifiers.
From PTSrk.SelfConsistency Require ArithmeticOrderDeductions.
From PTSHw Require HWDeduction HWArithmetic.
Import ListNotations.
Local Open Scope nat_scope.
Unset Implicit Arguments.

Definition sentence n i j := hfm_prefix n (le (Var i)(Var j)).
Lemma close T I p (dom:formula_wf T(interp_domain I)=true)
 (root:Provable T(translate I p)) n : Provable T(translate I(hfm_prefix n p)).
Proof.
 induction n;[exact root|apply D_Gen].
 eapply D_MP;[refine(D_Ax (LK _ _) _)|exact IHn].
 unfold axiom_formula,guard;cbn [raw_axiom formula_wf];rewrite (provable_language IHn),dom;reflexivity.
Qed.
Lemma on_cut cut n i (ok:formula_wf TEA cut=true):
 Provable TEA(translate (ea_arithmetic_interpretation cut)(sentence n i i)).
Proof.
 apply close;[exact ok|].
 exact (HWDeduction.closed_proof _
  (ArithmeticOrderDeductions.ArithmeticOrderDeductions.reflexive [] (HWArithmetic.Source.Var i))).
Qed.
Definition diagonal n i m : Transfer.family(full_nat_translation m(sentence n i i)).
Proof.
 assert(h:Provable TH(full_nat_translation m(sentence n i i))).
 { apply close;[apply h_nat_minus_template_language|].
   change(Provable TH(Imp(Not(mem(Var i)(Var i)))(Eq(Var i)(Var i)))).
   apply theory_context_empty_provable,theory_context_weaken;[reflexivity|].
   apply TC_theorem;exact(D_Ax (LEqRefl (Var i)) eq_refl). }
 pose(c:=certified_single_proof h);exact(@Transfer.from_certificate (certificate c) _ (certificate_ok c)).
Defined.

Definition mark i j := if i=?j then 1 else 0.
Definition tuple n i := map(mark i)(seq 0 n).
Lemma slot n i j (within:j<n):nth j(tuple n i)0=mark i j.
Proof.
 unfold tuple;transitivity(nth j (map(mark i)(seq 0 n))(mark i 0)).
 - apply nth_indep;now rewrite length_map,length_seq.
 - rewrite map_nth,seq_nth by assumption;reflexivity.
Qed.
Lemma ground n i j (hi:i<n)(hj:j<n)(ne:i<>j) :
 ~predicate_arithmetic_denote(Ground.assignment(tuple n i))(le(Var i)(Var j)).
Proof.
 change (~(N.of_nat(nth i(tuple n i)0%nat)<=N.of_nat(nth j(tuple n i)0%nat))%N).
 rewrite !slot by assumption;unfold mark;rewrite Nat.eqb_refl,(proj2(Nat.eqb_neq _ _) ne);lia.
Qed.
Lemma from_stage n i j (hi:i<n)(hj:j<n) m b
 (present:Transfer.closed_at(Transfer.classifier(sentence n i j)m b)) : i=j.
Proof.
 destruct(Nat.eq_dec i j)as [eq|ne];[assumption|exfalso].
 pose(xs:=tuple n i);assert(len:length xs=n)by(unfold xs,tuple;now rewrite length_map,length_seq).
 apply(Quantifiers.countertuple m xs (le(Var i)(Var j)) (Quantifiers.order _ _ _)
  ltac:(cbn;rewrite len;apply andb_true_iff;split;now apply Nat.ltb_lt) (ground n i j hi hj ne)).
 unfold Ground.sentence;rewrite len;apply(@FiniteTruth.every_level _ _ _ present).
Qed.
Lemma from_ea n i j (hi:i<n)(hj:j<n)
 (proved:Provable TEA(ea_superexp_translation(sentence n i j)) \/
         Provable TEA(ea_double_superexp_translation(sentence n i j))) : i=j.
Proof.
 destruct(Nat.eq_dec i j)as [eq|ne];[assumption|exfalso].
 pose(v:=Ground.assignment(tuple n i)).
 apply(ground n i j hi hj ne). apply(Equivalence.open_ea n _ (fun t=>v(n+t)) v);[reflexivity|].
 destruct proved as [one|two];[apply ea_superexp_translation_standard,Standard.sound,one|
 apply ea_double_superexp_translation_standard,Standard.sound,two].
Qed.
Definition stages n i j m := exists b,inhabited(Transfer.closed_at(Transfer.classifier(sentence n i j)m b)).
Theorem characterization n i j (hi:i<n)(hj:j<n) m :
 (Provable TEA(ea_superexp_translation(sentence n i j)) <-> i=j) /\
 (Provable TEA(ea_double_superexp_translation(sentence n i j)) <-> i=j) /\
 (stages n i j m <-> i=j).
Proof.
 split;[split;[intro h;apply(from_ea n i j hi hj);now left|intros ->;apply on_cut;reflexivity]|].
 split;split.
 - intro h;apply(from_ea n i j hi hj);now right.
 - intros ->;apply on_cut;reflexivity.
 - intros [b [value]];exact(from_stage _ _ _ hi hj _ _ value).
 - intros ->;destruct(diagonal n j m)as [first later];exists first;constructor;apply later;lia.
Qed.
Print Assumptions diagonal.
Print Assumptions from_stage.
Print Assumptions characterization.
