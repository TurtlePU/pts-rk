(** Fixed relation-algebra certificate over the shared arithmetic table bank. *)
From Uniform Require Import Language Certificates.
From ModelPacking Require Reflection.
From ModelTruth Require Algebra.

Inductive relation := same | member | hierarchy.
Definition edge a x y := match a with
 | same => Eq x y
 | member => row (V 5)(V 6)x y
 | hierarchy => row (V 5)(V 11)x y end.
Definition digit e i x := row (V 13)(V 14)(index e i)x.
Definition matching a i j r := within 22 (V 1)
 (within 26 (V 0) (within 27 (V 0)
 (Arr (digit (V 22) (V i) (V 26))
 (Arr (digit (V 22) (V j) (V 27))
 (Algebra.equivalent (Algebra.incidence r 22) (edge a (V 26)(V 27))))))).
Definition atomic a := within 17 (V 12) (within 18 (V 12)
 (witness 21 (V 2) (matching a 17 18 21))).
Definition arrow r s t := within 22 (V 1)
 (Algebra.equivalent (Algebra.incidence t 22) (Arr (Algebra.incidence r 22)(Algebra.incidence s 22))).
Definition arrows := within 20 (V 2)(within 19 (V 2)(witness 21 (V 2) (arrow 20 19 21))).
Definition total := within 22 (V 1)(within 23 (V 0)
 (witness 24 (V 1)(Algebra.update 22 23 24))).
Definition copy := within 17 (V 12) (Arr (Le (Next(V 17))(V 12))
 (within 26 (V 0)(Arr (digit (V 22)(V 17)(V 26))
                        (digit (V 24)(Next(V 17))(V 26))))).
Definition pushed := within 22 (V 1)(within 23 (V 0)(within 24 (V 1)
 (Arr (Algebra.update 22 23 24) (Both (digit (V 24)(N 0)(V 23)) copy)))).
Definition layout := Both (Le(N 0)(V 1)) (Both total pushed).
Definition basis := Both layout (Both (atomic same)(Both (atomic member)(atomic hierarchy))).
Definition certificate := Both Algebra.laws (Both arrows basis).
Definition bounded : Reflection.bounded certificate.
Proof.
 unfold certificate,basis,layout,total,pushed,copy,atomic,matching,arrows,arrow,digit,edge,
 Algebra.laws,Algebra.closure,Algebra.negative,Algebra.quantified,Algebra.incidence,Algebra.box,
 Algebra.update,Algebra.equivalent,Not,row.
 repeat first [apply Reflection.b_all|apply Reflection.b_ex|apply Reflection.b_both|apply Reflection.b_arr|
   apply Reflection.b_eq|apply Reflection.b_le|apply Reflection.b_bot|discriminate].
Defined.
