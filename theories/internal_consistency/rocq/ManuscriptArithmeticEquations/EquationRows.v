(** Install the exact written equation, including both endpoints, using
    already checked syntax and the physical immediate child certificates. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticClauseInvariant
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornConstruction ArithmeticHornInstanceSyntax
 ArithmeticLocalAssignments ArithmeticHornProofs ArithmeticLogicalDeductions ArithmeticEquality ArithmeticSuccessorDeductions.
From ManuscriptArithmeticEquations Require Import EquationProgram.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticHornProofs.ArithmeticHornProofs
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition rows H n qs := ArithmeticClauseInvariant.formulas
 (map (fun q : opcode*list term=>fact H n (fst q) (snd q)) qs).
Lemma values G H n qs (P:derives G (rows H n qs)) :
 derives G (ArithmeticClauseInvariant.values (ArithmeticHornInstanceSyntax.predicate H n) (map request qs)).
Proof.
 induction qs as [|[op xs] qs IH]; [exact P|].
 unfold rows in *; cbn [map fst snd request ArithmeticClauseInvariant.formulas ArithmeticClauseInvariant.values] in *.
 rewrite ArithmeticHornInstanceSyntax.predicate_inst; apply and_intro;
 [eapply and_left;exact P|apply IH;eapply and_right;exact P].
Defined.
Definition position k := match k with contract=>0|left pi=>1|right pi=>2|left lambda=>3|right lambda=>4|
 left app=>5|right app=>6|refl=>7|reduce=>8|sym=>9|trans=>10 end.
Local Ltac cases k := destruct k; repeat match goal with p:parent |- _ =>destruct p end.
Lemma slot k : nth_error EquationProgram.program (position k) = Some (EquationProgram.clause k).
Proof. cases k;reflexivity. Qed.
Definition arity k := match k with contract|left _|right _=>5|refl=>2|reduce|sym=>4|trans=>6 end.
Lemma width k : ArithmeticClauseFormula.local_count (body (EquationProgram.clause k))=arity k.
Proof. cases k;reflexivity. Qed.
Theorem install G V R m H k a (M : derives G (EquationProgram.model V R m H))
 (B : forall i,i<arity k -> derives G (Le (a i) V))
 (C : derives G (rows H (Succ V) (child k a)))
 (S : derives G (rows R m (syntax k a)))
 (P : derives G (Le (invoke (operation k) (fields k a)) V)) :
 derives G (fact H (Succ V) (operation k) (fields k a)).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G EquationProgram.program (EquationProgram.clause k) (position k) V R m H (Succ V) a);
   [apply slot|exact M|rewrite width;exact B| | | | |apply ArithmeticSuccessorDeductions.successor_monotone,P].
 - cases k; apply eq_reflexivity.
 - cases k; apply eq_reflexivity.
 - pose proof (values _ _ _ _ C) as D; cases k; exact D.
 - pose proof (values _ _ _ _ S) as D; cases k; exact D.
Defined.
Print Assumptions install.
