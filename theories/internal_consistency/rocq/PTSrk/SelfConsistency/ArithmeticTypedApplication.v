(** Assemble neutral and beta application from actual recursive computations.
    The dependent readback square remains an explicit local input here. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticPairDeductions ArithmeticFactTransport
 ArithmeticNormalizedProgram ArithmeticHereditaryProgram ArithmeticHereditaryConstructors ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormalOperations ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment
 ArithmeticTypedReplacementSyntax ArithmeticTypingLocalConstructors ArithmeticWorkerTransportNeutral ArithmeticReadbackFunctionality.
Module ArithmeticTypedApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition not_lambda G f u : derives G (Not (lambda (binary TApp f u))).
Proof.
 apply imp_intro;eapply eliminate;[|apply here].
 unfold raise;cbn [rename_formula].
 eapply imp_elim;[apply (numeral_distinct (tag_number TApp) (tag_number TLam));discriminate|].
 eapply ArithmeticPairDeductions.first;apply here.
Defined.
Definition neutral_worker G Q q r n a b u (MQ:derives G (conditions Q))
 (HW:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Apply
 [r;n;ArithmeticWorkerTransportNeutral.head_term q a b;u;binary TApp (ArithmeticWorkerTransportNeutral.head_term q a b) u]) (worker_bound Q))) :
 derives G (fact (worker_table Q) (Succ (worker_bound Q)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Apply)
 [r;n;ArithmeticWorkerTransportNeutral.head_term q a b;u;binary TApp (ArithmeticWorkerTransportNeutral.head_term q a b) u]).
Proof.
 destruct q;cbn [ArithmeticWorkerTransportNeutral.head_term] in *;
 [eapply ArithmeticHereditaryConstructors.apply_sort|eapply ArithmeticHereditaryConstructors.apply_variable|
  eapply ArithmeticHereditaryConstructors.apply_product|eapply ArithmeticHereditaryConstructors.apply_application];
 [exact (worker_model G Q MQ)|exact HW|exact (worker_model G Q MQ)|exact HW|
  exact (worker_model G Q MQ)|exact HW|exact (worker_model G Q MQ)|exact HW].
Defined.
Definition neutral_normal G Q q n a b u (MQ:derives G (conditions Q))
 (BN:derives G (Le n (worker_bound Q)))
 (BO:derives G (Le (binary TApp (ArithmeticWorkerTransportNeutral.head_term q a b) u) (worker_bound Q)))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal Q n (ArithmeticWorkerTransportNeutral.head_term q a b)))
 (NU:derives G (ArithmeticHereditaryNormalSyntax.normal Q n u)) :
 derives G (ArithmeticHereditaryNormalSyntax.normal Q n (binary TApp (ArithmeticWorkerTransportNeutral.head_term q a b) u)).
Proof.
 destruct q;cbn [ArithmeticWorkerTransportNeutral.head_term] in *;
 eapply ArithmeticHereditaryNormalOperations.neutral_apply;
 [discriminate|exact MQ|exact BN|exact BO|exact NF|exact NU|
  discriminate|exact MQ|exact BN|exact BO|exact NF|exact NU|
  discriminate|exact MQ|exact BN|exact BO|exact NF|exact NU|
  discriminate|exact MQ|exact BN|exact BO|exact NF|exact NU].
Defined.
Definition neutral G P Q q r k C n D E f u A B Ctype Cnew x y z a av b bv du dc s
 (MQ:derives G (conditions Q))
 (RF:derives G (replaced Q r n E f (ArithmeticWorkerTransportNeutral.head_term q x y)))
 (RU:derives G (replaced Q r n E u z))
 (RC:derives G (replaced Q r n E Ctype Cnew))
 (TF:derives G (typing Q n D (ArithmeticWorkerTransportNeutral.head_term q x y) (binary TPi A B)))
 (TU:derives G (typing Q n D z A))
 (TA:derives G (typing Q n D A (unary TSort a)))
 (TB:derives G (typing Q (Succ n) (binary GExtend D A) B (unary TSort b)))
 (TC:derives G (typing Q n D Cnew (unary TSort b)))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal Q n (ArithmeticWorkerTransportNeutral.head_term q x y)))
 (NU:derives G (ArithmeticHereditaryNormalSyntax.normal Q n z))
 (NC:derives G (ArithmeticHereditaryNormalSyntax.normal Q n Cnew))
 (QU:derives G (fact (normal_table Q) (Succ (normal_bound Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;z;du;z]))
 (QC:derives G (fact (normal_table Q) (Succ (normal_bound Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;s;dc;Cnew]))
 (NA:derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Natural [a;av]))
 (NB:derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Natural [b;bv]))
 (HS:derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Substitute [Zero;z;B;s]))
 (HA:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Apply
 [r;n;ArithmeticWorkerTransportNeutral.head_term q x y;z;binary TApp (ArithmeticWorkerTransportNeutral.head_term q x y) z]) (worker_bound Q)))
 (HR:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace
 [r;n;E;binary TApp f u;binary TApp (ArithmeticWorkerTransportNeutral.head_term q x y) z]) (worker_bound Q)))
 (HT:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing
 [n;D;binary TApp (ArithmeticWorkerTransportNeutral.head_term q x y) z;Cnew]) (normal_bound Q))) :
 derives G (ArithmeticTypedReplacementSyntax.result P Q (worker_bound Q) (worker_bound Q) (worker_table Q)
 r k C n D E (binary TApp f u) Ctype).
Proof.
 pose proof (ArithmeticHereditaryNormalOperations.root_field G Q ArithmeticHereditaryProgram.Replace
 [r;n;E;binary TApp f u;binary TApp (ArithmeticWorkerTransportNeutral.head_term q x y) z] 1 HR) as BN.
 pose proof (ArithmeticHereditaryNormalOperations.root_field G Q ArithmeticHereditaryProgram.Replace
 [r;n;E;binary TApp f u;binary TApp (ArithmeticWorkerTransportNeutral.head_term q x y) z] 4 HR) as BO.
 assert (BC:derives G (Le Cnew (worker_bound Q))).
 { apply reflects;exact (field_bound G _ _ (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) [r;n;E;Ctype;Cnew] 4 RC). }
 eapply ArithmeticTypedReplacementSyntax.introduce;[exact BO|exact BC| |exact RC| | |].
 - eapply ArithmeticHereditaryConstructors.replace_application;
   [exact (worker_model G Q MQ)|exact RF|exact RU|exact (neutral_worker G Q q r n x y z MQ HA)|exact HR].
 - exact (ArithmeticTypingLocalConstructors.application G _ _ _ _ n D (ArithmeticWorkerTransportNeutral.head_term q x y) z A B Cnew du z a av b bv dc s
   (normal_model G Q MQ) (original_model G Q MQ) TF TU TU TA TB TC NC QU QC NA NB HS HT).
 - exact (neutral_normal G Q q n x y z MQ BN BO NF NU).
 - apply imp_intro,imp_intro,false_elim;eapply imp_elim;[apply not_lambda|apply here].
Defined.
Definition beta G P Q q k C n D E f u A body z v V Ctype Cnew s dv dc b bv
 (MQ:derives G (conditions Q))
 (RF:derives G (replaced Q (Succ q) n E f (binary TLam A body)))
 (RU:derives G (replaced Q (Succ q) n E u z))
 (RC:derives G (replaced Q (Succ q) n E Ctype Cnew))
 (RS:derives G (fact (worker_table Q) (Succ (worker_bound Q)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.SubstituteForm) [q;Zero;n;body;z;v]))
 (TV:derives G (typing Q n D v V))
 (NV:derives G (ArithmeticHereditaryNormalSyntax.normal Q n v))
 (RV:derives G (fact (normal_table Q) (Succ (normal_bound Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;s;dv;V]))
 (RN:derives G (fact (normal_table Q) (Succ (normal_bound Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;s;dc;Cnew]))
 (NB:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [b;bv]))
 (RB:derives G (Le bv (Succ q)))
 (TC:derives G (typing P k C Ctype (unary TSort b)))
 (HA:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Apply [Succ q;n;binary TLam A body;z;v]) (worker_bound Q)))
 (HR:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [Succ q;n;E;binary TApp f u;v]) (worker_bound Q))) :
 derives G (ArithmeticTypedReplacementSyntax.result P Q (worker_bound Q) (worker_bound Q) (worker_table Q)
 (Succ q) k C n D E (binary TApp f u) Ctype).
Proof.
 pose proof (ArithmeticReadbackFunctionality.readback_unique G true _ _ _ _ n s dv dc V Cnew
 (original_model G Q MQ) (normal_model G Q MQ) RV RN) as EV.
 assert (BV:derives G (Le v (worker_bound Q))) by
 exact (ArithmeticHereditaryNormalOperations.root_field G Q ArithmeticHereditaryProgram.Replace [Succ q;n;E;binary TApp f u;v] 4 HR).
 assert (BC:derives G (Le Cnew (worker_bound Q))).
 { apply reflects;exact (field_bound G _ _ (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) [Succ q;n;E;Ctype;Cnew] 4 RC). }
 pose proof (ArithmeticTypedEnvironment.class_intro G P (Succ q) k C Ctype b bv NB RB TC) as CL.
 eapply ArithmeticTypedReplacementSyntax.introduce;[exact BV|exact BC| |exact RC| |exact NV|].
 - eapply ArithmeticHereditaryConstructors.replace_application;
   [exact (worker_model G Q MQ)|exact RF|exact RU| |exact HR].
   exact (ArithmeticHereditaryConstructors.apply_beta G _ _ _ _ q n A body z v (worker_model G Q MQ) RS HA).
 - eapply ArithmeticFactTransport.transport;[|exact TV].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EV|exact tt]]]].
 - apply imp_intro,imp_intro;apply under,under;exact CL.
Defined.
End ArithmeticTypedApplication.
Print Assumptions ArithmeticTypedApplication.neutral.
Print Assumptions ArithmeticTypedApplication.beta.
