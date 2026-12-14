(** Instantiate the common receiver of the contextual induction with the
    scratch pair consumed by the terminal step service. *)
From Stdlib Require Import List.
From ObserverContextWalk Require Export Driver.
From ManuscriptCostedContext Require TerminalAction Scratch.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticDigitBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation z W V X:=(Add(Succ W)(Add X V)).
Theorem at_scratch G W R V H X O Y K N S T n e x y tag dir a E q d p k (root:Root.action dir)
 (raw:derives G(model W R(Succ W))) (syntax:derives G(TypingProgram.model V R(Succ W)H))
 (old:derives G(ObservationProgram.model X R(Succ W)O)) (cost:derives G(CostProgram.model Y K))
 (dst:derives G(ObservationProgram.model(Scratch.observer(z W V X)N)R(Succ W)S)) (dt:derives G(CostProgram.model(Scratch.costs N)T))
 (edge:derives G(fact H(Succ V) Context[n;e;x;y])) (I:derives G(accepted X O Y K tag a E(incoming dir x y)q d p k))(cap:derives G(Le k N)):
 derives G(BoundedPair.result(Scratch.observer(z W V X)N)S(Scratch.costs N)T tag a E(incoming dir y x)q p k).
Proof.
 pose(cfg:=params V H R W X O Y K (Scratch.observer(z W V X)N) S (Scratch.costs N) T N).
 apply(Driver.run G cfg tag dir root d n e x y a E q p k);[|exact edge|exact I|exact cap].
 apply and_intro;[exact syntax|apply and_intro;[exact old|apply and_intro;[exact cost|apply and_intro]]].
 - exact(Scratch.sufficient G R (Succ W) S T (z W V X) N dst dt).
 - apply and_intro;[apply reflexive|apply and_intro;[exact raw|unfold limits;repeat apply and_intro]].
   + apply ArithmeticAdditionCancellation.extend_right.
   + eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
   + eapply transitive;apply ArithmeticDigitBounds.extend_left.
Qed.
Theorem terminal (roots:forall dir,Root.action dir):TerminalAction.contextual_action.
Proof. intros G W R V H X O Y K N S T n e x y dir a E q d p k raw syntax old cost dst dt edge I cap;
 exact(at_scratch G W R V H X O Y K N S T n e x y true dir a E q d p k (roots dir) raw syntax old cost dst dt edge I cap). Qed.
Print Assumptions at_scratch.
Print Assumptions terminal.
