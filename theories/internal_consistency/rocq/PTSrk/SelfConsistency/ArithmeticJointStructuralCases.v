(** All structural typed replacement cases retain the exact recursive worker
    table. Typing and normality use separate models and an explicit output
    envelope. No root computation or output-normality premise is assumed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticPairDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticHereditaryProgram ArithmeticHereditaryConstructors ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormalOperations ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax
 ArithmeticTypingLocalConstructors ArithmeticTypedSort ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticTreeCodes ArithmeticTypedEnvironment ArithmeticJointApplicationAssembly
 ArithmeticHereditaryNormal ArithmeticHereditaryFacts ArithmeticTypedSortRule ArithmeticNumericConstructors
 ArithmeticNormalizedFacts ArithmeticModelCarrier ArithmeticArgumentPruning ArithmeticTypedBinders.
Module ArithmeticJointStructuralCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticTreeCodes.ArithmeticTreeCodes.

Definition original_fact G N Q op xs (MN:derives G (conditions N)) (MQ:derives G (conditions Q))
 (CB:derives G (Le (syntax_bound N) (syntax_bound Q)))
 (HF:derives G (fact (syntax_table N) (Succ (syntax_bound N)) op xs)) :
 derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G _ _ _ _ op xs CB
 (original_model G N MN) (original_model G Q MQ) HF). Defined.

Definition normal_output G N Q r n E t u
 (MN:derives G (conditions N)) (MQ:derives G (conditions Q))
 (CB:derives G (Le (syntax_bound N) (syntax_bound Q)))
 (CN:derives G (Le (normal_bound N) (normal_bound Q)))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N n E))
 (RF:derives G (replaced N r n E t u)) :
 derives G (ArithmeticHereditaryNormalSyntax.normal Q n u).
Proof. exact (ArithmeticJointApplicationAssembly.normal_fact G N Q ArithmeticNormalizedProgram.Normal _
 MN MQ CB CN (ArithmeticHereditaryNormal.replace_normal G N r n E t u MN RF NE)). Defined.

Definition variable G P N Q L r k C n D E a i A u V
 (MN:derives G (conditions N)) (MQ:derives G (conditions Q))
 (CB:derives G (Le (syntax_bound N) (syntax_bound Q)))
 (CN:derives G (Le (normal_bound N) (normal_bound Q)))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N n E))
 (HN:derives G (fact (syntax_table N) (Succ (syntax_bound N)) Natural [a;i]))
 (HG:derives G (get N E i u)) (HR:derives G (replaced N r n E A V))
 (HT:derives G (typing Q n D u V))
 (HH:derives G (Imp (lambda u) (classified P r k C A)))
 (HU:derives G (Le u L)) (HV:derives G (Le V L))
 (HC:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace
  [r;n;E;unary TVar a;u]) (worker_bound N))) :
 derives G (ArithmeticTypedReplacementSyntax.result P Q L (worker_bound N) (worker_table N)
 r k C n D E (unary TVar a) A).
Proof.
 assert (RF:derives G (replaced N r n E (unary TVar a) u)).
 { eapply ArithmeticHereditaryConstructors.replace_variable;
   [exact (worker_model G N MN)|exact HG|exact HN|exact HC]. }
 eapply ArithmeticJointApplicationAssembly.result_of_point;[exact HU|exact HV|].
 unfold ArithmeticTypedReplacementSyntax.point.
 apply and_intro;[exact RF|apply and_intro;[exact HR|apply and_intro;[exact HT|apply and_intro;[|]]]].
 - exact (normal_output G N Q r n E (unary TVar a) u MN MQ CB CN NE RF).
 - apply imp_intro,imp_intro;eapply imp_elim;[apply under,under;exact HH|apply here].
Defined.

Definition sort G P N Q L r k C n D E a v
 (MN:derives G (conditions N)) (MQ:derives G (conditions Q))
 (CB:derives G (Le (syntax_bound N) (syntax_bound Q)))
 (CN:derives G (Le (normal_bound N) (normal_bound Q)))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N n E))
 (HD:derives G (ArithmeticNormalizedFacts.fact (normal_table Q) (Succ (normal_bound Q)) ArithmeticNormalizedProgram.Wf [n;D]))
 (HN:derives G (fact (syntax_table N) (Succ (syntax_bound N)) Natural [a;v]))
 (BU:derives G (Le (unary TSort a) L)) (BV:derives G (Le (unary TSort (nc 0)) L))
 (HA:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [r;n;E;unary TSort a;unary TSort a]) (worker_bound N)))
 (HZ:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [r;n;E;unary TSort (nc 0);unary TSort (nc 0)]) (worker_bound N)))
 (HT:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [n;D;unary TSort a;unary TSort (nc 0)]) (normal_bound Q))) :
 derives G (ArithmeticTypedReplacementSyntax.result P Q L (worker_bound N) (worker_table N)
 r k C n D E (unary TSort a) (unary TSort (nc 0))).
Proof.
 pose proof (ArithmeticHereditaryNormalOperations.root_field G N ArithmeticHereditaryProgram.Replace
  [r;n;E;unary TSort a;unary TSort a] 1 HA) as BN.
 pose proof (ArithmeticHereditaryNormalOperations.root_field G N ArithmeticHereditaryProgram.Replace
  [r;n;E;unary TSort a;unary TSort a] 4 HA) as BA.
 pose proof (ArithmeticHereditaryNormalOperations.root_field G N ArithmeticHereditaryProgram.Replace
  [r;n;E;unary TSort (nc 0);unary TSort (nc 0)] 4 HZ) as BZ.
 assert (NZ:derives G (fact (syntax_table N) (Succ (syntax_bound N)) Natural [nc 0;Zero])).
 { apply ArithmeticNumericConstructors.zero;[exact (original_model G N MN)|eapply and_left;exact (capacities G N MN)]. }
 assert (RF:derives G (replaced N r n E (unary TSort a) (unary TSort a))).
 { eapply ArithmeticHereditaryConstructors.replace_sort;
   [exact (worker_model G N MN)|exact (ArithmeticTypedSort.scope_sort G N n a v MN HN BN BA)|exact HA]. }
 assert (RC:derives G (replaced N r n E (unary TSort (nc 0)) (unary TSort (nc 0)))).
 { eapply ArithmeticHereditaryConstructors.replace_sort;
   [exact (worker_model G N MN)|exact (ArithmeticTypedSort.scope_sort G N n (nc 0) Zero MN NZ BN BZ)|exact HZ]. }
 eapply ArithmeticJointApplicationAssembly.result_of_point;[exact BU|exact BV|].
 unfold ArithmeticTypedReplacementSyntax.point.
 apply and_intro;[exact RF|apply and_intro;[exact RC|apply and_intro;[|apply and_intro;[|]]]].
 - exact (ArithmeticTypedSortRule.sort G _ _ _ _ n D a v (original_model G Q MQ) (normal_model G Q MQ)
    HD (original_fact G N Q Natural _ MN MQ CB HN) HT).
 - exact (normal_output G N Q r n E (unary TSort a) (unary TSort a) MN MQ CB CN NE RF).
 - apply imp_intro,imp_intro,false_elim;eapply imp_elim;[apply ArithmeticTypedSort.not_lambda|apply here].
Defined.
Definition product G P N Q L r k C n D E A B Anew Bnew F d a av b bv c cv
 (MN:derives G (conditions N)) (MQ:derives G (conditions Q))
 (CB:derives G (Le (syntax_bound N) (syntax_bound Q)))
 (CN:derives G (Le (normal_bound N) (normal_bound Q)))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N n E))
 (HA:derives G (replaced N r n E A Anew))
 (HE:derives G (fact (worker_table N) (Succ (worker_bound N)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift) [E;F]))
 (HB:derives G (replaced N r (Succ n) (binary GExtend F (unary TVar (nc 0))) B Bnew))
 (TA:derives G (typing Q n D Anew (unary TSort a)))
 (TB:derives G (typing Q (Succ n) (binary GExtend D Anew) Bnew (unary TSort b)))
 (HR:derives G (fact (normal_table Q) (Succ (normal_bound Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;Anew;d;Anew]))
 (NHa:derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Natural [a;av]))
 (NHb:derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Natural [b;bv]))
 (NHc:derives G (fact (syntax_table N) (Succ (syntax_bound N)) Natural [c;cv]))
 (HM:derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Maximum [Succ av;bv;cv]))
 (HP:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace
 [r;n;E;binary TPi A B;binary TPi Anew Bnew]) (worker_bound N)))
 (HS:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace
 [r;n;E;unary TSort c;unary TSort c]) (worker_bound N)))
 (BU:derives G (Le (binary TPi Anew Bnew) L)) (BV:derives G (Le (unary TSort c) L))
 (HT:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing
 [n;D;binary TPi Anew Bnew;unary TSort c]) (normal_bound Q))) :
 derives G (ArithmeticTypedReplacementSyntax.result P Q L (worker_bound N) (worker_table N)
 r k C n D E (binary TPi A B) (unary TSort c)).
Proof.
 pose proof (ArithmeticHereditaryNormalOperations.root_field G N ArithmeticHereditaryProgram.Replace
  [r;n;E;binary TPi A B;binary TPi Anew Bnew] 1 HP) as BN.
 pose proof (ArithmeticHereditaryNormalOperations.root_field G N ArithmeticHereditaryProgram.Replace
  [r;n;E;unary TSort c;unary TSort c] 4 HS) as BS.
 assert (RF:derives G (replaced N r n E (binary TPi A B) (binary TPi Anew Bnew))).
 { exact (ArithmeticHereditaryConstructors.replace_product G _ _ _ _ r n E A B Anew Bnew F
    (worker_model G N MN) HA HE HB HP). }
 assert (RC:derives G (replaced N r n E (unary TSort c) (unary TSort c))).
 { eapply ArithmeticHereditaryConstructors.replace_sort;
   [exact (worker_model G N MN)|exact (ArithmeticTypedSort.scope_sort G N n c cv MN NHc BN BS)|exact HS]. }
 eapply ArithmeticJointApplicationAssembly.result_of_point;[exact BU|exact BV|].
 unfold ArithmeticTypedReplacementSyntax.point.
 apply and_intro;[exact RF|apply and_intro;[exact RC|apply and_intro;[|apply and_intro;[|]]]].
 - exact (ArithmeticTypingLocalConstructors.product G _ _ _ _ n D Anew Bnew Anew d a av b bv c cv
    (normal_model G Q MQ) (original_model G Q MQ) TA HR TB NHa NHb
    (original_fact G N Q Natural _ MN MQ CB NHc) HM HT).
 - exact (normal_output G N Q r n E (binary TPi A B) (binary TPi Anew Bnew) MN MQ CB CN NE RF).
 - apply imp_intro,imp_intro,false_elim;eapply imp_elim;[apply ArithmeticTypedBinders.product_not_lambda|apply here].
Defined.
Definition abstraction G P N Q L r k C n D E A B t Anew Bnew tnew F d a av b bv
 (MN:derives G (conditions N)) (MQ:derives G (conditions Q))
 (CB:derives G (Le (syntax_bound N) (syntax_bound Q)))
 (CN:derives G (Le (normal_bound N) (normal_bound Q)))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N n E))
 (HA:derives G (replaced N r n E A Anew))
 (HE:derives G (fact (worker_table N) (Succ (worker_bound N)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift) [E;F]))
 (HB:derives G (replaced N r (Succ n) (binary GExtend F (unary TVar (nc 0))) B Bnew))
 (HU:derives G (replaced N r (Succ n) (binary GExtend F (unary TVar (nc 0))) t tnew))
 (TA:derives G (typing Q n D Anew (unary TSort a)))
 (TB:derives G (typing Q (Succ n) (binary GExtend D Anew) Bnew (unary TSort b)))
 (TU:derives G (typing Q (Succ n) (binary GExtend D Anew) tnew Bnew))
 (NB:derives G (ArithmeticHereditaryNormalSyntax.normal Q (Succ n) Bnew))
 (HR:derives G (fact (normal_table Q) (Succ (normal_bound Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;Anew;d;Anew]))
 (NHa:derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Natural [a;av]))
 (NHb:derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Natural [b;bv]))
 (HP:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace
 [r;n;E;binary TPi A B;binary TPi Anew Bnew]) (worker_bound N)))
 (HUH:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace
 [r;n;E;binary TLam A t;binary TLam Anew tnew]) (worker_bound N)))
 (BU:derives G (Le (binary TLam Anew tnew) L)) (BV:derives G (Le (binary TPi Anew Bnew) L))
 (HT:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing
 [n;D;binary TLam Anew tnew;binary TPi Anew Bnew]) (normal_bound Q))) :
 derives G (ArithmeticTypedReplacementSyntax.result P Q L (worker_bound N) (worker_table N)
 r k C n D E (binary TLam A t) (binary TPi A B)).
Proof.
 assert (RF:derives G (replaced N r n E (binary TLam A t) (binary TLam Anew tnew))).
 { exact (ArithmeticHereditaryConstructors.replace_lambda G _ _ _ _ r n E A t Anew tnew F
    (worker_model G N MN) HA HE HU HUH). }
 assert (RC:derives G (replaced N r n E (binary TPi A B) (binary TPi Anew Bnew))).
 { exact (ArithmeticHereditaryConstructors.replace_product G _ _ _ _ r n E A B Anew Bnew F
    (worker_model G N MN) HA HE HB HP). }
 eapply ArithmeticJointApplicationAssembly.result_of_point;[exact BU|exact BV|].
 unfold ArithmeticTypedReplacementSyntax.point.
 apply and_intro;[exact RF|apply and_intro;[exact RC|apply and_intro;[|apply and_intro;[|]]]].
 - exact (ArithmeticTypingLocalConstructors.lambda G _ _ _ _ n D Anew tnew Anew Bnew d a av b bv
    (normal_model G Q MQ) (original_model G Q MQ) TA HR TA TB NB TU NHa NHb HT).
 - exact (normal_output G N Q r n E (binary TLam A t) (binary TLam Anew tnew) MN MQ CB CN NE RF).
 - apply imp_intro,false_elim;eapply imp_elim;[apply here|apply ArithmeticTypedEnvironment.lambda_intro].
Defined.
End ArithmeticJointStructuralCases.
Print Assumptions ArithmeticJointStructuralCases.variable.
Print Assumptions ArithmeticJointStructuralCases.sort.
Print Assumptions ArithmeticJointStructuralCases.product.
Print Assumptions ArithmeticJointStructuralCases.abstraction.
