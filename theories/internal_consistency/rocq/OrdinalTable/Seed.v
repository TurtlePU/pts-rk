From Stdlib Require Import Arith.PeanoNat Lia.
From Uniform Require Import Language Certificates GroundLogic Validation.
From AppendixA Require FiniteCodes.
From ModelData Require Table.
From ModelPacking Require Reflection.
From OrdinalTable Require Check Raw.

Local Ltac row_fact := rewrite Validation.row_iff by (first [discriminate|intros;reflexivity]).
Local Ltac enter i fit := apply Reflection.all_eval;[discriminate|intros i fit].
Local Ltac expose := cbn [Validation.holds value set Nat.eqb] in *.
Theorem physical k v (score:v 0=k)(top:v 1=Table.top k)
 (period:v 2=Table.period k)(member:v 3=Table.membership k)(ordinals:v 9=Raw.payload k) :
 Validation.holds v Check.validator.
Proof.
 unfold Check.validator;split.
 - unfold Check.base;split;[change (0<=v 1);lia|split].
   + unfold Check.ord;row_fact;cbn [value];rewrite period,ordinals;apply Raw.ord;[lia|lia|reflexivity].
   + unfold Check.empty_column,Check.top;enter z fit. unfold Not,Check.mem;cbn [Validation.holds].
     row_fact;expose;rewrite period,member;rewrite Raw.mem by lia.
     unfold FiniteCodes.member;rewrite Nat.bits_0;discriminate.
 - split.
   + unfold Check.total,Check.score,Check.top;enter i fit.
     apply Reflection.ex_eval;[discriminate|exists (FiniteCodes.ordinal i);split].
     * expose;rewrite top;apply Raw.fits;lia.
     * unfold Check.ord;row_fact;expose;rewrite period,ordinals;apply Raw.ord;[lia|apply Raw.fits;lia|reflexivity].
   + split.
     * unfold Check.function,Check.score,Check.top;enter i fit;enter a fa;enter b fb.
       unfold Check.ord;cbn [Validation.holds];repeat row_fact;expose.
       rewrite period,ordinals,!Raw.ord by lia;congruence || intuition congruence.
     * unfold Check.step,Check.score,Check.top;enter i fit;intro next;enter a fa;enter b fb.
       unfold Check.ord;cbn [Validation.holds];repeat row_fact;expose.
       rewrite period,ordinals,!Raw.ord by lia. intros [-> ->].
       unfold Check.insert_column,Check.top;enter z fz.
       unfold Check.iff_,Check.mem;cbn [Validation.holds];repeat row_fact;expose.
       rewrite period,member,!Raw.mem by (try apply Raw.fits;lia).
       apply FiniteCodes.ordinal_succ.
Qed.
Theorem standard k : proves (Raw.fields k) Check.validator.
Proof. apply (proj1 (Reflection.ground _ Check.bounded _)),(physical k);reflexivity. Qed.
Print Assumptions physical.
Print Assumptions standard.
