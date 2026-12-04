(** Copy an arbitrary six-rule telescope to prescribed receivers and recover
    its ordinary original Context at the same depth and type telescope. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptCompactContext Require Import State.
From ManuscriptCompactContext Require Support Walk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition params V H W R U P X L z i:=nth i[V;H;W;R;U;P;X;L;z]Zero.
Section Recovery.
Variables(G:list formula)(V H W R U P X L z:term).
Context (oldraw:derives G(model W R(Succ W)))(oldsix:derives G(TypingProgram.model V R(Succ W)H))
 (newraw:derives G(model U P(Succ U)))(newsix:derives G(TypingProgram.model X P(Succ U)L))
 (ur:derives G(Le(Support.width z)U))(xr:derives G(Le(Support.width z)X)).
Definition setup:derives G(frame(params V H W R U P X L z)):=
 and_intro _ _ _ oldraw(and_intro _ _ _ oldsix(and_intro _ _ _ newraw(and_intro _ _ _ newsix(and_intro _ _ _ ur xr)))).
End Recovery.
Section Rows.
Variables(G:list formula)(V H W R U P X L z n D E:term).
Context (oldraw:derives G(model W R(Succ W)))(oldsix:derives G(TypingProgram.model V R(Succ W)H))
 (newraw:derives G(model U P(Succ U)))(newsix:derives G(TypingProgram.model X P(Succ U)L))
 (ur:derives G(Le(Support.width z)U))(xr:derives G(Le(Support.width z)X))
 (nfit:derives G(Le n z))(dfit:derives G(Le D z))(efit:derives G(Le E z))
 (wf:derives G(VariablePremises.wf V H n D E)).
Theorem both:derives G(And(VariablePremises.wf X L n D E)(fact P(Succ U)Context[n;D])).
Proof.
 exact(Walk.run G(params V H W R U P X L z)true n D E
 (setup _ _ _ _ _ _ _ _ _ _ oldraw oldsix newraw newsix ur xr)
 (and_intro _ _ _ nfit(and_intro _ _ _ dfit efit))wf).
Qed.
Definition copy:=and_left _ _ _ both.
Definition original:=and_right _ _ _ both.
End Rows.
Print Assumptions copy.
Print Assumptions original.
