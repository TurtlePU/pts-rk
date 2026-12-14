(** The first ten registers are the selected fields. Register 10 remains
    the quotient in the literal divisibility row. *)
From Uniform Require Import Language Certificates.
From ModelPacking Require Reflection.

Definition score := V 0.
Definition top := V 1.
Definition ord := row (V 2) (V 9).
Definition mem := row (V 2) (V 3).
Definition iff_ p q := Both (Arr p q) (Arr q p).
Definition empty_column := within 23 top (Not (mem (V 23) (N 0))).
Definition base := Both (Le (N 0) top) (Both (ord (N 0) (N 0)) empty_column).
Definition total := within 20 score (witness 21 top (ord (V 20) (V 21))).
Definition function := within 20 score (within 21 top (within 22 top
 (Arr (Both (ord (V 20) (V 21)) (ord (V 20) (V 22))) (Eq (V 21) (V 22))))).
Definition insert_column := within 23 top
 (iff_ (mem (V 23) (V 22)) (Either (Eq (V 23) (V 21)) (mem (V 23) (V 21)))).
Definition step := within 20 score (Arr (Le (Next (V 20)) score)
 (within 21 top (within 22 top
 (Arr (Both (ord (V 20) (V 21)) (ord (Next (V 20)) (V 22))) insert_column)))).
Definition validator := Both base (Both total (Both function step)).
Lemma bounded : Reflection.bounded validator.
Proof.
 unfold validator,base,total,function,step,insert_column,empty_column,iff_,Not,ord,mem,row,score,top.
 repeat first [apply Reflection.b_all;[discriminate|] | apply Reflection.b_ex;[discriminate|] |
   constructor].
Qed.
