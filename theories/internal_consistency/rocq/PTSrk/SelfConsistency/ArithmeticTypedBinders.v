(** Typed product and annotated-lambda results from the actual recursive
    computations. Quotation and model capacities remain explicit local inputs. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticPairDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticHereditaryProgram ArithmeticHereditaryConstructors ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormalOperations ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax
 ArithmeticTypingLocalConstructors ArithmeticTypedSort ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticTreeCodes ArithmeticTypedEnvironment.
Module ArithmeticTypedBinders.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticTreeCodes.ArithmeticTreeCodes.
Definition product_not_lambda G A B : derives G (Not (lambda (binary TPi A B))).
Proof.
 apply imp_intro;eapply eliminate;[|apply here].
 unfold raise;cbn [rename_formula].
 eapply imp_elim;[apply (numeral_distinct (tag_number TPi) (tag_number TLam));discriminate|].
 eapply ArithmeticPairDeductions.first;apply here.
Defined.
Definition product G P Q r k C n D E A B Anew Bnew F d a av b bv c cv
 (MQ:derives G (conditions Q))
 (HA:derives G (replaced Q r n E A Anew))
 (HE:derives G (fact (worker_table Q) (Succ (worker_bound Q)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift) [E;F]))
 (HB:derives G (replaced Q r (Succ n) (binary GExtend F (unary TVar (nc 0))) B Bnew))
 (TA:derives G (typing Q n D Anew (unary TSort a)))
 (TB:derives G (typing Q (Succ n) (binary GExtend D Anew) Bnew (unary TSort b)))
 (NA:derives G (ArithmeticHereditaryNormalSyntax.normal Q n Anew))
 (NB:derives G (ArithmeticHereditaryNormalSyntax.normal Q (Succ n) Bnew))
 (HR:derives G (fact (normal_table Q) (Succ (normal_bound Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;Anew;d;Anew]))
 (NHa:derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Natural [a;av]))
 (NHb:derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Natural [b;bv]))
 (NHc:derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Natural [c;cv]))
 (HM:derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Maximum [Succ av;bv;cv]))
 (HP:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace
 [r;n;E;binary TPi A B;binary TPi Anew Bnew]) (worker_bound Q)))
 (HS:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace
 [r;n;E;unary TSort c;unary TSort c]) (worker_bound Q)))
 (HT:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing
 [n;D;binary TPi Anew Bnew;unary TSort c]) (normal_bound Q))) :
 derives G (ArithmeticTypedReplacementSyntax.result P Q (worker_bound Q) (worker_bound Q) (worker_table Q)
 r k C n D E (binary TPi A B) (unary TSort c)).
Proof.
 pose proof (ArithmeticHereditaryNormalOperations.root_field G Q ArithmeticHereditaryProgram.Replace
 [r;n;E;binary TPi A B;binary TPi Anew Bnew] 1 HP) as BN.
 pose proof (ArithmeticHereditaryNormalOperations.root_field G Q ArithmeticHereditaryProgram.Replace
 [r;n;E;binary TPi A B;binary TPi Anew Bnew] 4 HP) as BP.
 pose proof (ArithmeticHereditaryNormalOperations.root_field G Q ArithmeticHereditaryProgram.Replace
 [r;n;E;unary TSort c;unary TSort c] 4 HS) as BS.
 eapply ArithmeticTypedReplacementSyntax.introduce;[exact BP|exact BS| | | | |].
 - exact (ArithmeticHereditaryConstructors.replace_product G _ _ _ _ r n E A B Anew Bnew F (worker_model G Q MQ) HA HE HB HP).
 - eapply ArithmeticHereditaryConstructors.replace_sort;
   [exact (worker_model G Q MQ)|exact (ArithmeticTypedSort.scope_sort G Q n c cv MQ NHc BN BS)|exact HS].
 - exact (ArithmeticTypingLocalConstructors.product G _ _ _ _ n D Anew Bnew Anew d a av b bv c cv
   (normal_model G Q MQ) (original_model G Q MQ) TA HR TB NHa NHb NHc HM HT).
 - exact (ArithmeticHereditaryNormalOperations.normal_node G Q PiNode n Anew Bnew MQ BN BP NA NB).
 - apply imp_intro,imp_intro,false_elim;eapply imp_elim;[apply product_not_lambda|apply here].
Defined.
Definition abstraction G P Q r k C n D E A B t Anew Bnew tnew F d a av b bv
 (MQ:derives G (conditions Q))
 (HA:derives G (replaced Q r n E A Anew))
 (HE:derives G (fact (worker_table Q) (Succ (worker_bound Q)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift) [E;F]))
 (HB:derives G (replaced Q r (Succ n) (binary GExtend F (unary TVar (nc 0))) B Bnew))
 (HU:derives G (replaced Q r (Succ n) (binary GExtend F (unary TVar (nc 0))) t tnew))
 (TA:derives G (typing Q n D Anew (unary TSort a)))
 (TB:derives G (typing Q (Succ n) (binary GExtend D Anew) Bnew (unary TSort b)))
 (TU:derives G (typing Q (Succ n) (binary GExtend D Anew) tnew Bnew))
 (NA:derives G (ArithmeticHereditaryNormalSyntax.normal Q n Anew))
 (NB:derives G (ArithmeticHereditaryNormalSyntax.normal Q (Succ n) Bnew))
 (NU:derives G (ArithmeticHereditaryNormalSyntax.normal Q (Succ n) tnew))
 (HR:derives G (fact (normal_table Q) (Succ (normal_bound Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;Anew;d;Anew]))
 (NHa:derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Natural [a;av]))
 (NHb:derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Natural [b;bv]))
 (HP:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace
 [r;n;E;binary TPi A B;binary TPi Anew Bnew]) (worker_bound Q)))
 (HUH:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace
 [r;n;E;binary TLam A t;binary TLam Anew tnew]) (worker_bound Q)))
 (HT:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing
 [n;D;binary TLam Anew tnew;binary TPi Anew Bnew]) (normal_bound Q))) :
 derives G (ArithmeticTypedReplacementSyntax.result P Q (worker_bound Q) (worker_bound Q) (worker_table Q)
 r k C n D E (binary TLam A t) (binary TPi A B)).
Proof.
 pose proof (ArithmeticHereditaryNormalOperations.root_field G Q ArithmeticHereditaryProgram.Replace
 [r;n;E;binary TLam A t;binary TLam Anew tnew] 1 HUH) as BN.
 pose proof (ArithmeticHereditaryNormalOperations.root_field G Q ArithmeticHereditaryProgram.Replace
 [r;n;E;binary TLam A t;binary TLam Anew tnew] 4 HUH) as BU.
 pose proof (ArithmeticHereditaryNormalOperations.root_field G Q ArithmeticHereditaryProgram.Replace
 [r;n;E;binary TPi A B;binary TPi Anew Bnew] 4 HP) as BP.
 eapply ArithmeticTypedReplacementSyntax.introduce;[exact BU|exact BP| | | | |].
 - exact (ArithmeticHereditaryConstructors.replace_lambda G _ _ _ _ r n E A t Anew tnew F (worker_model G Q MQ) HA HE HU HUH).
 - exact (ArithmeticHereditaryConstructors.replace_product G _ _ _ _ r n E A B Anew Bnew F (worker_model G Q MQ) HA HE HB HP).
 - exact (ArithmeticTypingLocalConstructors.lambda G _ _ _ _ n D Anew tnew Anew Bnew d a av b bv
   (normal_model G Q MQ) (original_model G Q MQ) TA HR TA TB NB TU NHa NHb HT).
 - exact (ArithmeticHereditaryNormalOperations.normal_node G Q LamNode n Anew tnew MQ BN BU NA NU).
 - apply imp_intro,false_elim;eapply imp_elim;[apply here|apply ArithmeticTypedEnvironment.lambda_intro].
Defined.
End ArithmeticTypedBinders.
Print Assumptions ArithmeticTypedBinders.product.
Print Assumptions ArithmeticTypedBinders.abstraction.

