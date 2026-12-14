(** Keep the original ambient typing, normality, and the strictly earlier
    occurrence together as a literal lambda is traversed repeatedly. The
    bound of each judgment is recovered from its actual rule premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticPositiveMonotonicity
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFusedCompactVariableOrigin ArithmeticFactTransport
 ArithmeticGuardedPlateauDescent ArithmeticGuardedPlateauChildren ArithmeticGuardedPlateauSource ArithmeticTypingRowDescent ArithmeticCapturedContractumReadback
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCapturedLowerEntry ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSymbolicRecursiveTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation key:=ArithmeticGuardedPlateauDescent.key.
Local Abbreviation xt:=(binary GExtend). Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation sort:=(unary TSort).
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|exact tt|assumption].
Definition source Q j n D t T:=And (typed Q n D t T)(ArithmeticTypingRowDescent.result false Q j (key n D t T)).
Lemma source_ren Q j n D t T f:rename_formula f (source Q j n D t T)=source (rename_parameters f Q)(rn f j)(rn f n)(rn f D)(rn f t)(rn f T).
Proof. unfold source;cbn [rename_formula];rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticTypingRowDescent.result_ren,ArithmeticGuardedPlateauDescent.key_ren;reflexivity. Qed.
Definition original G Q j table L op args (m:derives G (conditions Q))(s:derives G (ArithmeticTypingRowDescent.state Q j table L))
 (line:derives G (fact L (low Q)(ArithmeticNormalizedProgram.slot op) args)):
 derives G (ArithmeticNormalizedFacts.fact (normal_table Q)(low Q) op args).
Proof. apply and_intro;[exact (and_left _ _ _ line)|]. eapply ArithmeticPositiveMonotonicity.use_included;
 [exact (ArithmeticTypingRowDescent.original_rows _ _ _ _ _ m s)|exact (and_left _ _ _ line)|exact (and_right _ _ _ line)]. Defined.
Definition children Q j n D ann b T A C db:=And (Eq ann A)(And (Eq T (pi A C))
 (And (source Q j (Succ n)(xt D A) b C)(source Q j (Succ n)(xt D A) C (sort db)))).
Definition select G Q j n D t T ann b table L A C da db receipt
 (mq:derives G (conditions Q))(typed0:derives G (typed Q n D t T))(literal:derives G (Eq t (lam ann b)))
 (s:ArithmeticGuardedPlateauChildren.siblings G Q j n D ann b T table L A C da db receipt):
 derives G (children Q j n D ann b T A C db).
Proof.
 pose (eq:=symmetry _ _ _ (ArithmeticGuardedPlateauChildren.classification _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s)).
 assert (tt0:derives G (ty Q n D t (pi A C))) by (eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ typed0)];eqs).
 pose (p:=ArithmeticCapturedContractumReadback.body_typed _ _ _ _ _ _ _ _ _ mq (and_right _ _ _ typed0) tt0 literal).
 pose (r:=ArithmeticGuardedPlateauDescent.earlier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s).
 pose (st:=ArithmeticGuardedPlateauChildren.clock s).
 pose (ct:=original _ _ _ _ _ _ _ mq st (ArithmeticGuardedPlateauChildren.classifier s)).
 pose (cn:=original _ _ _ _ _ _ _ mq st (ArithmeticGuardedPlateauChildren.normalized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s)).
 unfold children,source;apply and_intro;[exact (and_left _ _ _ p)|apply and_intro;[exact eq|apply and_intro]].
 - apply and_intro;[exact (and_right _ _ _ p)|exact (and_left _ _ _ r)].
 - apply and_intro;[apply and_intro;[exact ct|exact cn]|exact (and_right _ _ _ r)].
Defined.
Definition initial G Q n D t T (mq:derives G (conditions Q))(d:derives G (typed Q n D t T)):derives G (source Q (low Q) n D t T).
Proof. apply and_intro;[exact d|apply ArithmeticTypingRowDescent.from_typing;[exact mq|exact (and_left _ _ _ d)]]. Defined.
Definition descend G Q j n D t T ann b X (mq:derives G (conditions Q))(fit:derives G (Le (Succ j)(low Q)))
 (src:derives G (source Q (Succ j)n D t T))(literal:derives G (Eq t (lam ann b)))
 (use:forall J f A B db,mv G J f->derives J (children (rename_parameters f Q)(rn f j)(rn f n)(rn f D)(rn f ann)(rn f b)(rn f T) A B db)->derives J (rename_formula f X)):derives G X.
Proof.
 assert (same:derives G (Eq (key n D t T)(ArithmeticGuardedPlateauSource.code n D ann b T))) by (eapply ArithmeticFactTransport.call_equal;eqs).
 pose (typed0:=and_left _ _ _ src).
 assert (old:derives G (ArithmeticGuardedPlateauSource.common Q j n D ann b T)).
 { apply ArithmeticGuardedPlateauSource.descend;[exact fit|eapply left_equality;[apply successor;exact same|exact (and_left _ _ _ (and_left _ _ _ typed0))]|
 eapply ArithmeticGuardedPlateauDescent.recurred;[exact same|exact (and_right _ _ _ src)]]. }
 eapply ArithmeticGuardedPlateauChildren.open0;[exact old|]. intros J f m table L A B da db receipt s.
 pose proof (m _ typed0) as ds;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren in ds.
 pose proof (m _ mq) as mm;rewrite conditions_rename in mm. pose proof (m _ literal) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 exact (use J f A B db m (select _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mm ds eq s)).
Defined.
Definition empty G Q n D t T (s:derives G (source Q Zero n D t T)):derives G Bot.
Proof. eapply ArithmeticTypingRowDescent.no_row;[exact (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ s)))|exact (and_right _ _ _ s)]. Defined.
End ArithmeticFusedSymbolicRecursiveTyping.
Print Assumptions ArithmeticFusedSymbolicRecursiveTyping.descend.
Print Assumptions ArithmeticFusedSymbolicRecursiveTyping.empty.
