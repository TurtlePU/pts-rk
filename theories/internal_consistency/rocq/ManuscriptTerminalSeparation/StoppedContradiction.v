(** No stopped six-rule derivation inhabits the fresh classifier in the
    one-declaration probe context. EA constructs, measures, and transports
    all its finite observations along the written signed conversions. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts
 ArithmeticCheckerProgram ArithmeticQuantifierBlocks ArithmeticOrderDeductions ArithmeticLogicalDeductions.
From ManuscriptArithmeticTerminal Require FreshTest.
From ManuscriptArithmeticTyping Require TypingProgram GradeInduction HeadFacts StoppedHead.
From ManuscriptCostedContext Require TerminalAction.
From ObserverContextWalk Require Checked.
From ManuscriptTerminalSeparation Require QueryRoom.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation typing V H c t:=(GradeInduction.typed V H (Succ Zero) HeadFacts.probe_types HeadFacts.probe_grades c t FreshTest.var0 Zero).
Theorem exclude G W R V H c t
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (zero_index:derives G(fact R(Succ W) Natural[nc 0;Zero]))
 (derivation:derives G(typing V H c t))(stopped:derives G(StoppedHead.stopped V H t)):derives G Bot.
Proof.
 exact(TerminalAction.exclude Checked.contextual_action G W R V H c c t raw six zero_index
   (QueryRoom.from_typing _ _ _ _ _ derivation) derivation stopped (ArithmeticOrderDeductions.reflexive _ _)).
Qed.
Definition sentence:=ArithmeticQuantifierBlocks.alls 6
 (Imp(model(Var 5)(Var 4)(Succ(Var 5)))
 (Imp(TypingProgram.model(Var 3)(Var 4)(Succ(Var 5))(Var 2))
 (Imp(fact(Var 4)(Succ(Var 5)) Natural[nc 0;Zero])
 (Imp(typing(Var 3)(Var 2)(Var 1)(Var 0))(Not(StoppedHead.stopped(Var 3)(Var 2)(Var 0))))))).
Theorem universal:derives [] sentence.
Proof. do 6 apply all_intro;do 5 apply imp_intro;eapply exclude;
 [do 4 apply under|do 3 apply under|do 2 apply under|apply under|];apply here. Qed.
Print Assumptions exclude.
Print Assumptions universal.
