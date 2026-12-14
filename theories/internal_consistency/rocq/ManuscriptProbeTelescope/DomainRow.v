(** Read the erasure of the actual newest declaration from the telescope
    certified by the body. The witness is bounded by the original table. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticLogicalDeductions ArithmeticEquality ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRelativeHornCases.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptProbeTelescope Require LocalRows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=TypingProgram.extend.
Definition contexts:=[ctx_nil;ctx_cons].
Lemma group:plan Children TypingProgram.program (map TypingProgram.clause contexts).
Proof. unfold contexts;cbn [TypingProgram.program instructions EquationProgram.program EquationProgram.instructions map List.app];
 repeat first[apply done|apply keep|eapply discard;[reflexivity|discriminate|]]. Qed.
Lemma context_family:family contexts Children.
Proof. intros k h; cbn in h;repeat destruct h as [<-|h];solve [reflexivity|contradiction]. Qed.
Theorem with_erasure G V R m H n D E A g Z (M:derives G(TypingProgram.model V R m H))
 (W:derives G(VariablePremises.wf V H(Succ n)(ext D A)(ext E g)))
 (use:forall J f,moves G J f->forall y,derives J(fact(rn f H)(Succ(rn f V))Code[rn f n;rn f A;y])->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply (TypingViews.inspect _ _ _ _ _ contexts Children _ _ group context_family M W).
 intros k I;destruct k;cbn in I;try solve [exfalso;intuition discriminate];intros J f a mv F C O.
   + apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|apply ArithmeticEquality.symmetry;exact(F 0)].
   + apply (use _ _ mv (a 6)).
     pose proof(F 1)as ctx;cbn [head_row TypingProgram.wf nth snd] in ctx;unfold ext in ctx;rewrite ArithmeticBinaryConstructors.binary_rename in ctx.
     eapply (ArithmeticFactTransport.transport _ _ _ _ [a 0;a 3;a 6]);[|exact (C 1 _ _ eq_refl)].
     split;[eapply imp_elim;[apply arithmetic,successor_injective|exact(F 0)]|].
     split;[exact(ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ ctx)|split;[apply eq_reflexivity|exact tt]].
Qed.
Print Assumptions with_erasure.
