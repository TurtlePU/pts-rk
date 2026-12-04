(** Allocate all three private tables and deliver a paid written proof in
    the caller's specified six model. Each input raw row can have its own table. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptSignedSubstitution Require Export Actual Bank.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation rn:=rename_term.
Theorem at_receiver G b v O H W0 R0 W R V K Wz Rz Wl Rl Wr Rr n k z d s t x y
 (raw0:derives G(raw W0 R0))(six0:derives G(TypingProgram.model O R0(Succ W0)H))
 (raw1:derives G(raw W R))(six1:derives G(TypingProgram.model V R(Succ W)K))
 (ow:derives G(Le O v))(rw:derives G(Le W0 v))(operand:derives G(Le z v))
 (raw_room:derives G(Le(it 1280 v)W))(six_room:derives G(Le(it 1536 v)V))
 (input:derives G(raw Wz Rz))(left_model:derives G(raw Wl Rl))(right_model:derives G(raw Wr Rr))
 (kn:derives G(Le k n))(scope:derives G(sc Wz Rz n z))(old:derives G(fact H(Succ O)(opcode_of b)[Succ n;d;s;t]))
 (left:derives G(fact Rl(Succ Wl)Substitute[k;z;s;x]))(right:derives G(fact Rr(Succ Wr)Substitute[k;z;t;y])):
 derives G(Receipt.packet b(it 1120 v)(leaves v)V K n d x y).
Proof.
 eapply(Bank.with_bank G v O H W0 R0 W R V K z _ raw0 six0 raw1 six1 ow rw operand raw_room six_room);intros J f m P S D bank.
 rewrite Receipt.packet_ren. unfold leaves,Workspace.price,calls;rewrite !ArithmeticTermTowerBounds.iterate_rename.
 pose(w:=rn f v). pose(e:=params w(rn f O)(rn f H)(rn f W0)(rn f R0)P S(rn f W)(rn f R)(rn f V)(rn f K)(it 1536 w)D(rn f z)Zero).
 change(derives J(setup e))in bank.
 apply(Receipt.paid J e b(rn f n)(rn f d)(rn f x)(rn f y)bank).
 eapply(Actual.from_rows J e b(rn f Wz)(rn f Rz)(rn f Wl)(rn f Rl)(rn f Wr)(rn f Rr)
 (rn f n)(rn f k)(rn f z)(rn f d)(rn f s)(rn f t)(rn f x)(rn f y)bank).
 - pose proof(m _ old)as h;rewrite fact_rename in h;exact h.
 - pose proof(m _ input)as h;unfold raw in h;rewrite model_rename in h;exact h.
 - pose proof(m _ left_model)as h;unfold raw in h;rewrite model_rename in h;exact h.
 - pose proof(m _ right_model)as h;unfold raw in h;rewrite model_rename in h;exact h.
 - exact(m _ kn).
 - pose proof(m _ scope)as h;unfold sc in h;rewrite fact_rename in h;exact h.
 - apply reflexive.
 - pose proof(m _ left)as h;rewrite fact_rename in h;exact h.
 - pose proof(m _ right)as h;rewrite fact_rename in h;exact h.
Qed.
Print Assumptions at_receiver.
