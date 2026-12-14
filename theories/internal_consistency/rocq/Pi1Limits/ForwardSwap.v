(** Two argument orders of the native five-lift addition graph in a single
    canonical diagram. At stage zero the raw atomic table separates them. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Theories Syntax Hilbert HSetSemantics HInterpretation EAInterpretation
 FullNATInterpretation HFiniteMarginSemantics.
From PTSrk.SelfConsistency Require ArithmeticAdditionOrder ArithmeticEquality
 ArithmeticLogicalDeductions.
From PTSHw Require HWDeduction HWArithmetic.
From FiniteArithmetic Require UniversalOrder.
From Pi1Reflection Require StandardPart.
From CutTransfer Require Prefix Transfer.
From Pi1Limits Require ForwardTable.
Import ListNotations.
Unset Implicit Arguments.

Definition row i j := Rel3 0 (Var i) (Var j) (Var 0).
Definition matrix := Imp (row 2 1) (row 1 2).
Definition sentence := hfm_prefix 3 matrix.
Definition cells (a:formula) := match a with
 | Rel2 0 (Var 1) (Var 0) => true
 | Eq (Var 0) (Var 1) => false
 | Eq _ _ => true
 | _ => false end.

Lemma syntax : pi1_pred_sentenceb sentence=true.
Proof. reflexivity. Qed.

Lemma table_bits :
 (ForwardTable.eval cells (full_nat_translation 0 (row 2 1)),
  ForwardTable.eval cells (full_nat_translation 0 (row 1 2))) = (true,false).
Proof. vm_compute; reflexivity. Qed.

Lemma margin_bits m : ForwardTable.eval cells (h_rank_margin_template m)=true.
Proof.
 induction m;[reflexivity|].
 change (negb (negb (negb (implb true (negb (ForwardTable.eval cells (h_rank_margin_template m))))))=true).
 now rewrite IHm.
Qed.
Lemma domain_bits m : ForwardTable.eval cells (h_nat_minus_template m)=true.
Proof.
 change (negb (implb (ForwardTable.eval cells h_nat_template)
              (negb (ForwardTable.eval cells (h_rank_margin_template m))))=true).
 rewrite margin_bits;reflexivity.
Qed.
Theorem stage_zero m : ~inhabited (Transfer.closed_at (Transfer.classifier sentence m 0)).
Proof.
 apply (ForwardTable.empty_at_zero cells);[reflexivity|].
 set (d:=ForwardTable.eval cells (h_nat_minus_template m)).
 change (implb d (implb d (implb d
   (implb (ForwardTable.eval cells (full_nat_translation 0 (row 2 1)))
          (ForwardTable.eval cells (full_nat_translation 0 (row 1 2))))))=false).
 unfold d;rewrite domain_bits. exact (f_equal (fun pair=>implb (fst pair) (snd pair)) table_bits).
Qed.

Lemma body_ea : Provable TEA (StandardPart.flat matrix).
Proof.
 pose (x:=HWArithmetic.Source.Var 2);pose(y:=HWArithmetic.Source.Var 1);pose(z:=HWArithmetic.Source.Var 0).
 refine (HWDeduction.closed_proof (HWArithmetic.Source.Imp
   (HWArithmetic.Source.Eq (HWArithmetic.Source.Add x y) z)
   (HWArithmetic.Source.Eq (HWArithmetic.Source.Add y x) z)) _).
 apply HWDeduction.A.imp_intro.
 eapply ArithmeticEquality.ArithmeticEquality.transitivity.
 - apply ArithmeticAdditionOrder.ArithmeticAdditionOrder.commutative.
 - apply ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.here.
Qed.
Theorem ordinary : Provable TEA (StandardPart.flat sentence).
Proof. apply D_Gen,D_Gen,D_Gen,body_ea. Qed.
Theorem cuts :
 Provable TEA (ea_superexp_translation sentence) /\
 Provable TEA (ea_double_superexp_translation sentence).
Proof. split;apply UniversalOrder.close;[reflexivity|exact body_ea|reflexivity|exact body_ea]. Qed.

Definition eventual (classic:h_classical) : Transfer.family (full_nat_translation 0 sentence) :=
  @Transfer.double_cut classic sentence syntax (proj2 cuts).

Theorem positive_threshold m (family:Transfer.family (full_nat_translation m sentence)) :
  0 < projT1 family.
Proof. destruct family as [[|b] tail];[exfalso;apply (stage_zero m);constructor;apply tail;lia|cbn;lia]. Qed.
Print Assumptions table_bits.
Print Assumptions stage_zero.
Print Assumptions cuts.
Print Assumptions ordinary.
Print Assumptions eventual.
Print Assumptions positive_threshold.
