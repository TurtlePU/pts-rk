(** Actual Push-zero environments supply the beta reset's source length.
    The scope target capacity is a fixed polynomial in the source worker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticCallSyntax ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticPolynomialEnvironmentScopeRecovery
 ArithmeticPushScopeRecovery ArithmeticEnvironmentLength ArithmeticIdentityLogarithmicBounds ArithmeticVariableListBounds.
Module ArithmeticBetaSourceDepth.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Definition scope_capacity V:=query EnvScope [V;Succ V;V].
Definition syntax_capacity V:=ArithmeticPolynomialEnvironmentScopeRecovery.syntax_limit (scope_capacity V).
Lemma scope_capacity_rename V f : rename_term f (scope_capacity V)=scope_capacity (rename_term f V).
Proof. unfold scope_capacity,query;rewrite invoke_rename;reflexivity. Qed.
Lemma syntax_capacity_rename V f : rename_term f (syntax_capacity V)=syntax_capacity (rename_term f V).
Proof. unfold syntax_capacity;rewrite ArithmeticPolynomialEnvironmentScopeRecovery.syntax_limit_rename,scope_capacity_rename;reflexivity. Qed.
Definition head G V U n u E (HP:derives G (ArithmeticHereditaryFacts.fact U (Succ V) Push [Zero;n;u;E])) :
 derives G (Le (query EnvScope [n;Succ n;E]) (scope_capacity V)).
Proof.
 apply pair_monotone;[apply reflexive|apply pair_monotone;[|apply pair_monotone;[apply successor_monotone|apply pair_monotone;[|apply reflexive]]]];
 apply reflects;first [exact (field_bound G U (Succ V) (slot Push) [Zero;n;u;E] 1 HP)|
 exact (field_bound G U (Succ V) (slot Push) [Zero;n;u;E] 3 HP)].
Defined.
Definition scoped G B R V U W T Q n u E
 (MR:derives G (model B R (Succ B)))
 (MU:derives G (ArithmeticHereditaryFacts.model V R (Succ B) U (Succ V)))
 (MT:derives G (model W T (Succ W)))
 (MQ:derives G (ArithmeticHereditaryFacts.model (scope_capacity V) T (Succ W) Q (Succ (scope_capacity V))))
 (CS:derives G (Le (syntax_capacity V) W))
 (SU:derives G (fact R (Succ B) Scope [n;u]))
 (HP:derives G (ArithmeticHereditaryFacts.fact U (Succ V) Push [Zero;n;u;E])) :
 derives G (ArithmeticPushScopeRecovery.result (scope_capacity V) Q n E).
Proof. eapply ArithmeticPushScopeRecovery.recover;[exact MR|exact MU|exact MT|exact MQ|exact CS|eapply head;exact HP|exact SU|exact HP]. Defined.
Definition logarithmic G B R V U W T Q n u E L
 (MR:derives G (model B R (Succ B)))
 (MU:derives G (ArithmeticHereditaryFacts.model V R (Succ B) U (Succ V)))
 (MT:derives G (model W T (Succ W)))
 (MQ:derives G (ArithmeticHereditaryFacts.model (scope_capacity V) T (Succ W) Q (Succ (scope_capacity V))))
 (CS:derives G (Le (syntax_capacity V) W))
 (SU:derives G (fact R (Succ B) Scope [n;u]))
 (HP:derives G (ArithmeticHereditaryFacts.fact U (Succ V) Push [Zero;n;u;E]))
 (HE:derives G (Le E (Exp L))) : derives G (Le (Exp (Succ n)) L).
Proof. eapply ArithmeticEnvironmentLength.logarithmic;[exact MQ|
 exact (scoped G B R V U W T Q n u E MR MU MT MQ CS SU HP)|exact HE]. Defined.
Definition identity_capacity G B R V U W T Q n u E L
 (MR:derives G (model B R (Succ B)))
 (MU:derives G (ArithmeticHereditaryFacts.model V R (Succ B) U (Succ V)))
 (MT:derives G (model W T (Succ W)))
 (MQ:derives G (ArithmeticHereditaryFacts.model (scope_capacity V) T (Succ W) Q (Succ (scope_capacity V))))
 (CS:derives G (Le (syntax_capacity V) W))
 (SU:derives G (fact R (Succ B) Scope [n;u]))
 (HP:derives G (ArithmeticHereditaryFacts.fact U (Succ V) Push [Zero;n;u;E]))
 (HE:derives G (Le E (Exp L))) :
 derives G (Le (ArithmeticVariableListBounds.limit (Succ n)) (Exp (ArithmeticIdentityLogarithmicBounds.logarithm L))).
Proof. apply ArithmeticIdentityLogarithmicBounds.capacity;
 exact (logarithmic G B R V U W T Q n u E L MR MU MT MQ CS SU HP HE). Defined.
End ArithmeticBetaSourceDepth.
Print Assumptions ArithmeticBetaSourceDepth.scoped.
Print Assumptions ArithmeticBetaSourceDepth.identity_capacity.
