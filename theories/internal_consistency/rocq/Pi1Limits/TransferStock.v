(** A single input-independent binary word for both cut compilers. All its
    Hilbert conclusions are fixed closed sentences, with no margin parameter. *)
From Stdlib Require Import Lists.List NArith.NArith Bool.Bool.
From Hw Require Import Theories ProofCode BinaryCodec HSetSemantics.
From Pi1Limits Require Import RelativeSumLocal.
From Pi1Limits Require TransferBasis TransferRecurrence HZeroWords ZeroMarginLaws ZeroMarginChecked
 ZeroMarginCalibration RelativeSumWords SumArithmeticSeed DirectNumbers.
Import ListNotations.
Unset Implicit Arguments.

Definition operations := TransferBasis.operations.
Definition successors := [ZeroMarginLaws.addS;ZeroMarginLaws.mulS;ZeroMarginLaws.expS].
Definition local_rules := map ZeroMarginChecked.arithmetic successors ++
 map ZeroMarginChecked.atomic operations ++ [ZeroMarginChecked.subpairs;ZeroMarginChecked.covering].
Definition slots := map TransferBasis.pair_law operations ++ map TransferBasis.local_law local_rules.
Definition accepts (c:positive):bool:=TransferBasis.check_words 0 slots(code_bits c).
Example count : length slots=19%nat. Proof. reflexivity. Qed.

Section Install.
Variable c:positive.
Variable ok:accepts c=true.
Lemma ea op:Provable TEA(SumArithmeticSeed.formula_at op).
Proof.
 apply(proj1(RelativeSumWords.deduction TEA _));apply(TransferBasis.extracted 0 slots(code_bits c)ok(TransferBasis.pair_law op)).
 apply in_or_app;left;apply in_map;destruct op;repeat first [left;reflexivity|right].
Qed.
Lemma local s (has:In s local_rules):Provable TH(ZeroMarginChecked.sentence s).
Proof.
 apply(proj1(RelativeSumWords.deduction TH _));apply(TransferBasis.extracted 0 slots(code_bits c)ok(TransferBasis.local_law s)).
 apply in_or_app;right;now apply in_map.
Qed.
Lemma arithmetic:ZeroMarginLaws.certificate.
Proof.
 intros[| | | | |].
 - exact HZeroWords.addition.
 - apply(local(ZeroMarginChecked.arithmetic ZeroMarginLaws.addS));repeat first[left;reflexivity|right].
 - exact HZeroWords.multiplication.
 - apply(local(ZeroMarginChecked.arithmetic ZeroMarginLaws.mulS));repeat first[left;reflexivity|right].
 - exact HZeroWords.power.
 - apply(local(ZeroMarginChecked.arithmetic ZeroMarginLaws.expS));repeat first[left;reflexivity|right].
Qed.
Lemma sum:RelativeSumLocal.certificate.
Proof. constructor;[intro op;apply(local(ZeroMarginChecked.atomic op));destruct op|
 apply(local ZeroMarginChecked.subpairs)|apply(local ZeroMarginChecked.covering)];repeat first[left;reflexivity|right]. Qed.

Definition compile(two:bool):DirectNumbers.produces two:=TransferRecurrence.both ea arithmetic sum two.
End Install.

Theorem existence (classic:h_classical):exists c,accepts c=true.
Proof.
 destruct(ZeroMarginCalibration.fixed classic)as[ar su].
 assert(h:forall s,In s slots -> exists w,TransferBasis.check 0 s w=true).
 { intros[|op|s] member.
   - apply in_app_or in member. destruct member as[h|h];apply in_map_iff in h;destruct h as[a [eq _]];discriminate.
   - apply code_checker_complete,SumArithmeticSeed.classical_proofs,classic.
   - apply code_checker_complete. destruct s as[a|o| |];[exact(ar a)|exact(RelativeSumLocal.atomic su o)|
      exact(RelativeSumLocal.subset su)|exact(RelativeSumLocal.cover su)]. }
 destruct(TransferBasis.packed 0 slots h)as[bits ok];exists(bits_code bits).
 unfold accepts;now rewrite code_bits_bits_code.
Qed.
Print Assumptions count.
Print Assumptions compile.
Print Assumptions existence.
