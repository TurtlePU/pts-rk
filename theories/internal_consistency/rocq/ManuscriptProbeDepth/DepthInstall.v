(** Replay a physical row using the same registers other than depth. *)
From Stdlib Require Import List Lia.
From ManuscriptProbeDepth Require Export DepthView DepthRoom.
From ManuscriptArithmeticTyping Require TypingRows TypingViews.
From ManuscriptArithmeticEquations Require EquationRows EquationProgram.
From PTSrk.SelfConsistency Require Import ArithmeticFactTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Definition raised (a:env) j:=match j with 0=>Succ(a 0)|S k=>a(S k) end.
Definition more (xs:list term):=match xs with []=>[]|n::tail=>Succ n::tail end.
Lemma new_output i a:output i(raised a)=(fst(output i a),more(snd(output i a))).
Proof. nodes i;reflexivity. Qed.
Lemma pieces i a:snd(output i a)=a 0::tl(snd(output i a)).
Proof. nodes i;reflexivity. Qed.
Lemma short i a:length(snd(output i a))<=4.
Proof. nodes i;cbn [output rule TypingProgram.head_row TypingProgram.er EquationProgram.fields snd length];lia. Qed.
Lemma rows_cons G H m op xs qs (D:derives G(fact H m op xs))(L:derives G(EquationRows.rows H m qs)):
 derives G(EquationRows.rows H m ((op,xs)::qs)).
Proof. exact(and_intro _ _ _ D L). Qed.
Lemma raw_rows G e i a (M:derives G(setup e))(F:TypingViews.premises G(e 3)(Succ(e 2))(ext i a)):
 derives G(EquationRows.rows(e 7)(Succ(e 6))(ext i(raised a))).
Proof.
 nodes i;repeat first[apply rows_cons|solve[apply eq_reflexivity]|
   solve[first[eapply(DepthRoom.scope _ e _ _ M)|eapply(DepthRoom.promote _ e _ _ M)];
     first[exact(F 0 _ _ eq_refl)|exact(F 1 _ _ eq_refl)|exact(F 2 _ _ eq_refl)|
           exact(F 3 _ _ eq_refl)|exact(F 4 _ _ eq_refl)|exact(F 5 _ _ eq_refl)]]].
Qed.
Lemma replay G e i a (M:derives G(setup e))(B:forall j,j<regs i->derives G(Le(a j)(e 0)))
 (R:derives G(fact(e 1)(Succ(e 0))(fst(output i a))(snd(output i a))))
 (C:derives G(EquationRows.rows(e 5)(Succ(e 4))(kids i(raised a))))
 (F:TypingViews.premises G(e 3)(Succ(e 2))(ext i a))(D:derives G(guard i a)):
 derives G(fact(e 5)(Succ(e 4))(fst(output i(raised a)))(snd(output i(raised a)))).
Proof.
 pose proof(raw_rows _ _ _ _ M F) as Raw.
 assert (Reg:forall j,j<regs i->derives G(Le(raised a j)(e 4))).
 { intros j lt;eapply transitive;[|eapply transitive;[apply covers|take M]].
   destruct j;[apply ArithmeticSuccessorDeductions.successor_monotone|apply successor_right];apply B,lt. }
 assert (Pay:derives G(Le(EquationProgram.request(output i(raised a)))(e 4))).
 { unfold EquationProgram.request;rewrite new_output;cbn [fst snd].
   pose proof(short i a) as L;rewrite (pieces i a) in L,R|-*.
   eapply transitive;[exact(next_fit _ _ _ _ _ _ L R)|take M]. }
 destruct i;first[eapply TypingRows.install;[take M|exact Reg|exact C|exact Raw| |exact Pay]|
   eapply TypingRows.equation;[take M|exact Reg|exact C|exact Raw|exact Pay]];
 first[apply eq_reflexivity|exact(successor_right _ _ _ D)].
Qed.
Print Assumptions replay.
