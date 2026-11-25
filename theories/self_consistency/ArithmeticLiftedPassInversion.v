(** Separate the two opcodes of the lifted finite least relation.
    In particular every proxy row comes from the genuine fixed copy graph. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornProofs ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticPositiveSyntax ArithmeticFiniteRelationConsequences ArithmeticHornClosureLaws ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticFactTransport ArithmeticStampCopyProgram ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors.
Module ArithmeticLiftedPassInversion.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticLiftedPassProgram.ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors.ArithmeticLiftedPassConstructors.
Local Abbreviation fs:=(nat->term).
Local Abbreviation cq:=ArithmeticStampCopyProgram.query.
Local Abbreviation cp:=ArithmeticStampCopyProgram.copied.
Definition alternatives G p op xs (M:derives G (tables p))(O:derives G (ArithmeticCheckerFacts.fact (p 1)(Succ(p 0)) op xs)):
 derives G (Or (program_at [proxy] (p 0)(p 4)(Succ(p 5))(p 1)(Succ(p 0))(invoke op xs))(program_at program (p 0)(p 2)(Succ(p 3))(p 1)(Succ(p 0))(invoke op xs))).
Proof. unfold program_at;rewrite !ArithmeticHornClosureLaws.instance_formula;eapply (ArithmeticFiniteRelationConsequences.invert G (relation (p 0)(p 2)(Succ(p 3))(p 4)(Succ(p 5))));[constructor;apply operator_bounded|exact M|eapply and_left;exact O|eapply and_right;exact O]. Defined.
Definition proxy_plan:plan Shift [proxy] [].
Proof. eapply discard;[reflexivity|discriminate|constructor]. Defined.
Definition rules_plan:plan Context program [].
Proof. unfold program,kinds;cbn [map];repeat (eapply discard;[reflexivity|discriminate|]);constructor. Defined.
Definition pass G p n t l u a (M:derives G (tables p))(O:derives G (seen p n t l u a)):
 derives G (program_at program (p 0)(p 2)(Succ(p 3))(p 1)(Succ(p 0))(query n t l u a)).
Proof. eapply or_elim;[exact (alternatives _ _ _ _ M O)|apply false_elim;exact (prune Shift [proxy] [] proxy_plan _ (p 0)(p 4)(Succ(p 5))(p 1)(Succ(p 0)) [n;t;l;u;a] (here _ _))|apply here]. Defined.
Theorem copy G p arg k t l a (M:derives G (tables p))(O:derives G (cp (p 1)(p 0) arg k t l a)):derives G (cp (p 4)(p 5) arg k t l a).
Proof. eapply or_elim;[exact (alternatives _ _ _ _ M O)| |apply false_elim;exact (prune Context program [] rules_plan _ (p 0)(p 2)(Succ(p 3))(p 1)(Succ(p 0)) [arg;k;t;l;a] (here _ _))].
 eapply (run [proxy] _ (p 0)(p 4)(Succ(p 5))(p 1)(Succ(p 0))(cq arg k t l a));[split;[|exact tt]|apply here].
 unfold branch,raise;rewrite ArithmeticStampCopyProgram.copied_rename.
 match goal with |-derives ?D _=>assert (E:forall i,derives D (Eq (nth i [Var 0;Var 1;Var 2;Var 3;Var 4] Zero)(up 5 (nth i [arg;k;t;l;a] Zero)))) by (intro i;exact (argument D proxy (p 4)(Succ(p 5))(p 1)(Succ(p 0)) Context [Var 0;Var 1;Var 2;Var 3;Var 4] [arg;k;t;l;a] i eq_refl (here _ _))) end.
 eapply ArithmeticFactTransport.transport;[|exact (external_premise _ proxy (p 4)(Succ(p 5))(p 1)(Succ(p 0))(cq arg k t l a) 0 Context [Var 0;Var 1;Var 2;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _))].
 repeat first [split|exact tt|exact (E 0)|exact (E 1)|exact (E 2)|exact (E 3)|exact (E 4)].
Qed.
End ArithmeticLiftedPassInversion.
Print Assumptions ArithmeticLiftedPassInversion.copy.
