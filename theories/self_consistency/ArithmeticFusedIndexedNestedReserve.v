(** The auxiliary equality checker can cover both physical workers and the ordinary substitution normalization price. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryCarrier
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticAuxiliaryScope ArithmeticAuxiliaryTypingConstructors
 ArithmeticScopeCarrier ArithmeticScopeViews ArithmeticBinaryConstructors ArithmeticRawReplacementProgram ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax
 ArithmeticRawInterchangeOperations ArithmeticWorkerBodyZeroProjection ArithmeticWorkerBodyZeroOutputs ArithmeticSubstitutionModelRecovery.
Module ArithmeticFusedIndexedNestedReserve.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Module P:=ArithmeticRawInterchangeSetup.ArithmeticRawInterchangeSetup.
Module S:=ArithmeticRawInterchangeSyntax.ArithmeticRawInterchangeSyntax.
Module R:=ArithmeticRawInterchangeOperations.ArithmeticRawInterchangeOperations.
Module B:=ArithmeticWorkerBodyZeroOutputs.ArithmeticWorkerBodyZeroOutputs.
Local Abbreviation single:=ArithmeticHereditaryProgram.SubstituteForm.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation rep:=ArithmeticTypedEnvironmentSyntax.replaced.
Definition reserve K J:=Add (Add (syntax_bound K) (worker_bound K)) (Add (syntax_bound J)
 (Add (ArithmeticScopeCarrier.scope_limit (normal_bound J)) (ArithmeticSubstitutionModelRecovery.size (worker_bound K)))).
Lemma reserve_ren K J f:rename_term f (reserve K J)=reserve (rename_parameters f K) (rename_parameters f J).
Proof. unfold reserve;cbn [rename_term];rewrite ArithmeticScopeCarrier.scope_limit_rename,ArithmeticSubstitutionModelRecovery.size_rename;reflexivity. Qed.
Local Ltac part:=first [apply reflexive|apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left|
 (eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];part)|
 (eapply transitive;[|apply ArithmeticDigitBounds.extend_left];part)].
Definition cover G K J Z (b:derives G (Le (reserve K J) Z)):derives G
 (And (Le (syntax_bound K) Z) (And (Le (worker_bound K) Z) (And (Le (syntax_bound J) Z)
 (And (Le (ArithmeticScopeCarrier.scope_limit (normal_bound J)) Z) (Le (ArithmeticSubstitutionModelRecovery.size (worker_bound K)) Z))))).
Proof.
 unfold reserve in b;repeat apply and_intro. all: eapply transitive;[|exact b];part.
Defined.
Local Ltac field a:=first [exact a|exact (and_left _ _ _ a)|let b:=constr:(and_right _ _ _ a) in field b].
Definition worker G K J Q op xs (mk:derives G (conditions K)) (mq:derives G (P.conditions Q))
 (b:derives G (Le (reserve K J) (P.bound Q)))
 (h:derives G (ArithmeticHereditaryFacts.fact (worker_table K) (Succ (worker_bound K)) op xs)):
 derives G (S.old Q op xs).
Proof.
 pose proof (cover _ _ _ _ b) as cb. eapply (ArithmeticHereditaryCarrier.two_model_fact G (worker_bound K) (P.bound Q) (syntax_bound K) (P.bound Q) (syntax_table K) (P.syntax_table Q) (worker_table K) (P.worker_table Q) op xs);
 [field cb|field cb|exact (original_model _ _ mk)|exact (R.syntax_model _ _ mq)|exact (worker_model _ _ mk)|exact (R.worker_model _ _ mq)|exact h].
Defined.
Definition raw G K J Q n E t x (mk:derives G (conditions K)) (mq:derives G (P.conditions Q))
 (b:derives G (Le (reserve K J) (P.bound Q))) (h:derives G (rep K Zero n E t x)):
 derives G (S.raw Q ArithmeticRawReplacementProgram.Replace [n;E;t;x]).
Proof. eapply ArithmeticWorkerBodyZeroProjection.project;[exact (R.worker_model _ _ mq)|exact (R.raw_model _ _ mq)|
 exact (worker _ _ _ _ _ _ mk mq b h)]. Defined.
Definition typed G K J Q n C t T (mj:derives G (conditions J)) (mq:derives G (P.conditions Q))
 (b:derives G (Le (reserve K J) (P.bound Q))) (h:derives G (ty J n C t T)):derives G (S.syntax Q Scope [n;t]).
Proof.
 pose proof (cover _ _ _ _ b) as cb. eapply (ArithmeticAuxiliaryScope.typing_scope G (normal_bound J) (syntax_bound J) (P.bound Q) (syntax_table J) (normal_table J) (P.syntax_table Q) n C t T);
 [field cb|exact (original_model _ _ mj)|exact (R.syntax_model _ _ mq)|exact (normal_model _ _ mj)|exact h|].
 eapply transitive;[apply ArithmeticScopeCarrier.field_limit;
 [exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ _ [n;C;t;T] 0 h)|
 exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ _ [n;C;t;T] 2 h)]|field cb].
Defined.
Definition substitute G K J Q n C D h U X V y (mk:derives G (conditions K)) (mj:derives G (conditions J)) (mq:derives G (P.conditions Q))
 (b:derives G (Le (reserve K J) (P.bound Q)))
 (function:derives G (ty J n C (binary TLam D h) X)) (argument:derives G (ty J n C U V))
 (row:derives G (ArithmeticHereditaryFacts.fact (worker_table K) (Succ (worker_bound K)) single [Zero;Zero;n;h;U;y])):
 derives G (S.target Q Substitute [Zero;U;h;y]).
Proof.
 pose proof (cover _ _ _ _ b) as cb.
 pose proof (typed _ _ _ _ _ _ _ _ mj mq b function) as fn.
 pose proof (ArithmeticScopeViews.node_children G LamNode _ _ n D h (R.syntax_model _ _ mq) fn) as parts.
 eapply R.export;[exact mq|].
 eapply (B.original_fact _ _ _ _ _ (worker_bound K));[apply and_intro;[exact (R.syntax_model _ _ mq)|exact (R.worker_model _ _ mq)]| |exact (worker _ _ _ _ _ _ mk mq b row)].
 unfold B.data;apply and_intro;[field cb|apply and_intro;[exact (and_right _ _ _ parts)|apply and_intro;[exact (typed _ _ _ _ _ _ _ _ mj mq b argument)|]]].
 repeat apply and_intro;apply ArithmeticDiscreteOrder.reflects;
 first [exact (ArithmeticCheckerFacts.field_bound G _ _ _ [Zero;Zero;n;h;U;y] 2 row)|
 exact (ArithmeticCheckerFacts.field_bound G _ _ _ [Zero;Zero;n;h;U;y] 3 row)|
 exact (ArithmeticCheckerFacts.field_bound G _ _ _ [Zero;Zero;n;h;U;y] 4 row)].
Defined.
End ArithmeticFusedIndexedNestedReserve.
Print Assumptions ArithmeticFusedIndexedNestedReserve.substitute.
Print Assumptions ArithmeticFusedIndexedNestedReserve.raw.
