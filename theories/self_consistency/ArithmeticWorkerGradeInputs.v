(** The incoming carrier pays for every raised label at once. Unranked environment operations keep their original computations. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticTreeCodes ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticAdditionOrder ArithmeticStructuralCallBounds
 ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming ArithmeticInductionSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticPrefixRules ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticBoundedDigits ArithmeticRememberedInvariant ArithmeticFiniteSets.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerGradeSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryFacts ArithmeticHereditaryCarrier ArithmeticModelCarrier.
Module ArithmeticWorkerGradeInputs.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
 ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Import ArithmeticWorkerGradeSyntax.ArithmeticWorkerGradeSyntax ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Definition setup P N d:=And (conditions P) (And (conditions N) (And (Le (syntax_bound P) (syntax_bound N)) (Le (ceiling (worker_bound P) d) (worker_bound N)))).
Lemma setup_rename P N d f:rename_formula f (setup P N d)=setup (rename_parameters f P) (rename_parameters f N) (rename_term f d).
Proof. unfold setup;cbn [rename_formula];rewrite !conditions_rename,ceiling_rename;reflexivity. Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition worker_source G P N d (S:derives G (setup P N d)):derives G (Le (worker_bound P) (worker_bound N)).
Proof. eapply transitive;[|do 3 eapply and_right;exact S];apply forget_successor,ArithmeticPairDeductions.left_bound. Defined.
Definition external G P N d op xs (S:derives G (setup P N d)) (H:derives G (fact (syntax_table P) (Succ (syntax_bound P)) op xs)):
 derives G (fact (syntax_table N) (Succ (syntax_bound N)) op xs).
Proof. eapply ArithmeticModelCarrier.original_fact;[get S|eapply original_model;get S|eapply original_model;get S|exact H]. Defined.
Definition old G P N d Q op xs (S:derives G (setup P N d)) (C:derives G (candidate (worker_bound P) (worker_table P) (worker_bound N) (worker_table N) d Q))
 (H:derives G (fact Q (Succ (worker_bound P)) (slot op) xs)):derives G (fact (worker_table N) (Succ (worker_bound N)) (slot op) xs).
Proof.
 eapply (ArithmeticHereditaryCarrier.two_model_fact G (worker_bound P) (worker_bound N) (syntax_bound P) (syntax_bound N) (syntax_table P) (syntax_table N) (worker_table P) (worker_table N) op xs);
 [exact (worker_source G P N d S)|get S|eapply original_model;get S|eapply original_model;get S|eapply worker_model;get S|eapply worker_model;get S|eapply ArithmeticRememberedInvariant.original_fact;[exact C|exact H]].
Defined.
Definition ranked op:=match op with Replace|Apply|SubstituteForm=>true|_=>false end.
Definition tracked G op (K:ranked op=true):derives G (test (code op)).
Proof. destruct op;try discriminate;first [apply or_left,eq_reflexivity|apply or_right,or_left,eq_reflexivity|apply or_right,or_right,eq_reflexivity]. Defined.
Definition impossible G op c (K:ranked op=false) (E:derives G (Eq (code op) c)) (D:derives G (test c)):derives G Bot.
Proof.
 unfold test in D;eapply or_elim;[exact D| |];[|eapply or_elim;[apply here| |]];
 match goal with |-derives (?F::?J) Bot =>
 let X:=fresh in assert (X:derives (F::J) (Eq (code op) c)) by (first [apply under;exact E|do 2 apply under;exact E]);
 eapply imp_elim;[|eapply ArithmeticEquality.transitivity;[exact X|apply here]];
 apply numeral_distinct;destruct op;discriminate end.
Defined.
Definition idle G W U T d op xs (K:ranked op=false):derives G (at_code W U T d (query op xs)).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,false_elim;eapply (impossible _ op (Var 2));[exact K| |apply here].
 unfold up,query;rewrite invoke_rename;eapply ArithmeticPairDeductions.first;apply under,here.
Defined.
Definition raised G P N d Q op r xs (K:ranked op=true) (C:derives G (candidate (worker_bound P) (worker_table P) (worker_bound N) (worker_table N) d Q))
 (H:derives G (fact Q (Succ (worker_bound P)) (slot op) (r::xs))):derives G (fact (worker_table N) (Succ (worker_bound N)) (slot op) (Add d r::xs)).
Proof.
 pose proof (ArithmeticRememberedInvariant.conclusion _ _ _ _ _ _ _ C H) as H1;rewrite property_inst in H1.
 exact (use G (worker_bound P) (worker_bound N) (worker_table N) d (code op) r (tuple_term xs) H1 (ArithmeticDiscreteOrder.reflects _ _ _ (and_left _ _ _ H)) (tracked G op K)).
Defined.
Definition headroom G P N d op r xs (S:derives G (setup P N d)) (H:derives G (Le (query op (r::xs)) (worker_bound P))):derives G (Le (query op (Add d r::xs)) (worker_bound N)).
Proof. eapply transitive;[exact (fits G (worker_bound P) d (code op) r (tuple_term xs) H)|get S]. Defined.
End ArithmeticWorkerGradeInputs.
Print Assumptions ArithmeticWorkerGradeInputs.raised.
