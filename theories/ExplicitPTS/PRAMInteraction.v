From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVerifier NetFullRun NetVerificationRate NetRateAlgebra
 PRAMSerialRates PRAMSerialVerifier Serial.
Import ListNotations.
(** A fixed checker receives only the head of the input chain. The same
    coefficients work for complete words, grouped bits and arbitrary
    bitstrings, including lengths that encode no number of words. *)
Theorem verification_by_interaction mode c:2<=c->exists a C d,
 (exists P e,balanced a mode c P e) /\
 (forall ws,Forall(fun w:list bool=>length w<=width c(length ws)) ws->word_result a mode c ws C d) /\
 (forall ws,Forall(fun w:list bool=>length w=width c(length ws)) ws->grouped_result a mode c ws C d) /\
 forall input,bit_result a mode c input C d.
Proof. intro Pos;destruct(NetVerificationRate.balanced_rate mode c)as [a[A[d Balanced]]];
 destruct(serial_from_balanced a mode c A d Pos Balanced)as [C R];exists a,C,(S d);split;[exists A,d;exact Balanced|exact R]. Qed.
Theorem head_only_lower_bound {state} (advance:state->action state) s mode c:2<=c->
 (forall input r,Serial.run advance r s input=Some true->encoded mode c input)->
 forall input r,Serial.run advance r s input=Some true->length input<r.
Proof. intros C Sound;apply (serial_lower_bound _ s c C);intros input r Go;
 destruct(Sound input r Go)as [ws[<- [W _]]];exists(length ws);apply(length_uniform _ ws W). Qed.
