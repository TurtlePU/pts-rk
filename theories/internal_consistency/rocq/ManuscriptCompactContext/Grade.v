(** Reinstall the literal grade lookup at an arbitrary cutoff. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptCompactContext Require Support Recovery Walk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Theorem copy G V H W R U P X L z E i g
 (oldraw:derives G(model W R(Succ W)))(oldsix:derives G(TypingProgram.model V R(Succ W)H))
 (newraw:derives G(model U P(Succ U)))(newsix:derives G(TypingProgram.model X P(Succ U)L))
 (ur:derives G(Le(Support.width z)U))(xr:derives G(Le(Support.width z)X))
 (efit:derives G(Le E z))(ifit:derives G(Le i z))(gfit:derives G(Le g z))
 (old:derives G(fact H(Succ V)Maximum[E;i;g])):derives G(fact L(Succ X)Maximum[E;i;g]).
Proof.
 exact(Walk.run G(Recovery.params V H W R U P X L z)false i E g
 (Recovery.setup _ _ _ _ _ _ _ _ _ _ oldraw oldsix newraw newsix ur xr)
 (and_intro _ _ _ ifit(and_intro _ _ _ efit gfit))old).
Qed.
Print Assumptions copy.
