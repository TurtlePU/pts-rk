(** The route constructors consume only the actual raw substitution, copy
    or lifted-pass observations. All three relations have independently
    selected finite carrier widths. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticCallSyntax ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticLocalAssignments ArithmeticRelativeHornSyntax ArithmeticRelativeHornConstruction ArithmeticPositiveClosureSyntax ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRoutes ArithmeticLiftedPassProgram.
Module ArithmeticOccurrenceRouteSteps.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticOccurrenceRoutes.ArithmeticOccurrenceRoutes.
Local Abbreviation fs:=(nat->term).
Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Definition copy_tables (p:fs)(i:nat):=match i with 0=>p 3|1=>p 2|2=>p 5|_=>p 4 end.
Definition previous k p s:=track p (s 0)(s 1)(s 2)(s 3)(s 4)(s 5)(match k with Copy=>Succ(s 6)|_=>s 6 end)(s 7)(s 8).
Definition output (p:fs) k s:=raw (p 1)(Succ(p 0)) Tree (arguments k s).
Definition copied (p:fs) (s:fs):=ArithmeticOccurrenceCopyDescent.move (copy_tables p)(s 11)(s 12)(s 13)(s 7)(s 8)(s 9)(s 10).
Definition swept (p:fs) (s:fs):=ArithmeticLiftedPassProgram.fact (p 6)(p 7)(s 6)(s 7)(s 8)(s 9)(s 10).
Definition proxy_at (p:fs)(s:fs):=raw (p 1)(Succ(p 0)) Substitute [s 11;s 12;s 7;s 9].
Definition arity k:=local_count (body (step k)).
Definition proxy_row G p s (M:derives G (tables p))(W:derives G (Le (p 3)(p 0)))(O:derives G (ArithmeticOccurrenceCopyDescent.subterm (copy_tables p)(s 11)(s 12)(s 7)(s 9))):derives G (proxy_at p s).
Proof.
 assert (B:derives G (Le (substitution s)(p 0))) by (eapply transitive;[apply reflects;eapply and_left;exact O|exact W]).
 eapply inside;[exact M|exact B|apply or_left].
 eapply (ArithmeticRelativeHornConstruction.select_rule 0 [proxy] proxy);[reflexivity|].
 pose (a:=fun i=>nth i [s 11;s 12;s 7;s 9] Zero);eapply (ArithmeticRelativeHornConstruction.rule_instance _ _ _ _ _ _ _ a);[|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|].
 - intros i j;eapply transitive;[exact (ArithmeticCallBounds.call_field G Substitute [s 11;s 12;s 7;s 9] i)|exact B].
 - change (derives G (And (inst (substitution s)(predicate (p 2)(Succ(p 3)))) (Eq Zero Zero)));rewrite predicate_inst;apply and_intro;[exact O|apply eq_reflexivity].
Defined.
Definition start G p s (M:derives G (tables p))(F:forall i,i<arity Start->derives G (Le (s i)(p 0)))(B:derives G (Le (invoke Tree (arguments Start s))(p 0))):derives G (output p Start s).
Proof. eapply inside;[exact M|exact B|apply or_right,or_right];eapply (ArithmeticRelativeHornConstruction.select_rule 0 [step Start;step Sweep] (step Start));[reflexivity|];eapply (ArithmeticRelativeHornConstruction.rule_instance _ _ _ _ _ _ _ s);[exact F|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity]. Defined.
Definition sweep G p s (M:derives G (tables p))(F:forall i,i<arity Sweep->derives G (Le (s i)(p 0)))(B:derives G (Le (invoke Tree (arguments Sweep s))(p 0)))(P:derives G (previous Sweep p s))(E:derives G (swept p s)):derives G (output p Sweep s).
Proof. eapply inside;[exact M|exact B|apply or_right,or_right];eapply (ArithmeticRelativeHornConstruction.select_rule 1 [step Start;step Sweep] (step Sweep));[reflexivity|];eapply (ArithmeticRelativeHornConstruction.rule_instance _ _ _ _ _ _ _ s);[exact F|apply eq_reflexivity|apply eq_reflexivity| |].
 - change (derives G (And (inst (past Sweep s)(predicate (p 1)(Succ(p 0)))) (Eq Zero Zero)));rewrite predicate_inst;apply and_intro;[exact P|apply eq_reflexivity].
 - change (derives G (And (inst (advanced s)(predicate (p 6)(Succ(p 7)))) (Eq Zero Zero)));rewrite predicate_inst;apply and_intro;[exact E|apply eq_reflexivity].
Defined.
Theorem copy G p s (M:derives G (tables p))(F:forall i,i<arity Copy->derives G (Le (s i)(p 0)))(B:derives G (Le (invoke Tree (arguments Copy s))(p 0)))(W:derives G (Le (p 3)(p 0)))
 (P:derives G (previous Copy p s))(E:derives G (copied p s))(C:derives G (Le (Succ(code (s 11)(s 12)(s 13)))(Exp(s 0)))):derives G (output p Copy s).
Proof.
 pose proof (proxy_row _ _ _ M W (and_left _ _ _ E)) as r;eapply inside;[exact M|exact B|apply or_right,or_left];eapply (ArithmeticRelativeHornConstruction.select_rule 0 [step Copy] (step Copy));[reflexivity|];eapply (ArithmeticRelativeHornConstruction.rule_instance _ _ _ _ _ _ _ s);[exact F|apply eq_reflexivity|apply and_intro;[exact C|apply eq_reflexivity]| |].
 - change (derives G (And (inst (past Copy s)(predicate (p 1)(Succ(p 0)))) (And (inst (substitution s)(predicate (p 1)(Succ(p 0)))) (Eq Zero Zero))));rewrite !predicate_inst;apply and_intro;[exact P|apply and_intro;[exact r|apply eq_reflexivity]].
 - change (derives G (And (inst (ArithmeticOccurrenceRoutes.copied s)(predicate (p 4)(Succ(p 5)))) (Eq Zero Zero)));rewrite predicate_inst;apply and_intro;[eapply and_right;exact E|apply eq_reflexivity].
Qed.
End ArithmeticOccurrenceRouteSteps.
Print Assumptions ArithmeticOccurrenceRouteSteps.copy.
