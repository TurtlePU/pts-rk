(** The final fresh erasure is installed from the original zero-index row.
    Every witness needed for this entry has a bound in its physical query. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticOrderDeductions ArithmeticPairDeductions.
From ManuscriptArithmeticTerminal Require FreshTest.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows HeadFacts GradeInduction StoppedHead.
From ManuscriptArithmeticTransport Require Import TraceActions MarkerStates.
From ManuscriptArithmeticTransport Require FundedTerminal EqualityTransport.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation fresh:=FreshTest.var0.
Local Abbreviation one:=(Succ Zero).
Definition query:=invoke Code [one;fresh;fresh].
Lemma erase G V R m H (model:derives G(TypingProgram.model V R m H)) (index:derives G(fact R m Natural [nc 0;Zero]))
 (space:derives G(Le query V)):derives G(fact H (Succ V) Code [one;fresh;fresh]).
Proof.
 pose (a:=fun i=>nth i [one;nc 0;Zero] Zero).
 eapply (TypingRows.install G V R m H erase_var a);[exact model| |apply eq_reflexivity|
 apply and_intro;[exact index|apply eq_reflexivity]|apply ArithmeticOrderDeductions.reflexive|exact space].
 intros [|[|[|i]]] l;try (cbn [TypingRows.arity] in l;lia);[| |apply ArithmeticOrderDeductions.zero].
 - exact (ArithmeticOrderDeductions.transitive _ _ _ _ (ArithmeticCallBounds.call_field G Code [one;fresh;fresh] 0) space).
 - eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|].
   exact (ArithmeticOrderDeductions.transitive _ _ _ _ (ArithmeticCallBounds.call_field G Code [one;fresh;fresh] 1) space).
Qed.
Theorem exclude G W V R H F M c t (model:derives G(TypingProgram.model V R (Succ W) H))
 (raw:derives G(ArithmeticCheckerFacts.model W R (Succ W))) (index:derives G(fact R (Succ W) Natural [nc 0;Zero]))
 (space:derives G(Le query V)) (growth:derives G(monotonic F M)) (sorts:derives G(seeds V F))
 (beta:derives G(EqualityTransport.steps V H F M)) (reject:derives G(Not(state F M fresh)))
 (type:derives G(typed V H one probe_types probe_grades c t fresh Zero)) (stop:derives G(stopped V H t))
 (room:derives G(Le c M)):derives G Bot.
Proof.
 eapply imp_elim;[exact reject|]. eapply grow;[exact growth|exact room|apply ArithmeticOrderDeductions.reflexive|].
 exact (FundedTerminal.terminal _ _ _ _ _ _ _ _ _ _ _ _ model raw growth sorts beta type stop
          (erase _ _ _ _ _ model index space) room).
Qed.
Print Assumptions erase.
Print Assumptions exclude.
