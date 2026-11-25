(** At a contracted source edge, inversion of the developed function gives
    the exact body used on both sides of a single substitution square. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCallBounds ArithmeticArgumentPruning ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticWorkerBodyParallelProgram ArithmeticPositiveMonotonicity ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticSuperdevelopment ArithmeticFusedZeroFrameWitnesses ArithmeticTypedEnvironment ArithmeticTypedShiftLambda ArithmeticSuperdevelopmentBinder ArithmeticSuperdevelopmentTriangleNode ArithmeticSuperdevelopmentSubstitutionSquare ArithmeticSuperdevelopmentSquareAt.
Module ArithmeticSuperdevelopmentTriangleBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax.ArithmeticParallelPassViewSyntax.
Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation fields:=ArithmeticSuperdevelopmentSubstitutionSquare.fields.
Local Abbreviation square:=ArithmeticSuperdevelopmentSubstitutionSquare.square.
Definition lambda_effect G p F U v a b (E:derives G (effect p F U v)) (S:derives G (Eq F (binary TLam a b))):derives G (contracted p b U v).
Proof.
 eapply or_elim;[exact E|apply false_elim;eapply imp_elim;[eapply and_left;apply here|eapply ArithmeticTypedShiftLambda.shape_equal;[apply symmetry;apply under;exact S|apply ArithmeticTypedEnvironment.lambda_intro]]|].
 eapply (ArithmeticSuperdevelopmentTriangleNode.open_beta _ p F U v);[apply here|].
 intros K g mv c d T B;rewrite contracted_rename.
 pose proof (mv _ (under _ _ _ S)) as SS;cbn [rename_formula] in SS;rewrite binary_rename in SS.
 eapply ArithmeticFactTransport.transport;[|exact B];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[|split;[apply eq_reflexivity|exact tt]]]].
 eapply binary_second;eapply transitivity;[apply symmetry;exact T|exact SS].
Defined.
Definition bounds G f L xs (K:list formula) (mv:ArithmeticFusedZeroFrameWitnesses.move G K f) (B:fields G L xs):fields K (rename_term f L) (map (rename_term f) xs).
Proof.
 intros i bound;rewrite map_length in bound;pose proof (mv _ (B i bound)) as H;cbn [rename_formula] in H.
 rewrite ArithmeticArgumentPruning.nth_rename in H || rewrite ArithmeticArgumentPruning.nth_rename;exact H.
Defined.
Theorem local G p W D R m L n a b x z F U v (M:derives G (ArithmeticSuperdevelopment.model W R m D))
 (C:derives G (Le (Succ (p 2)) m)) (I:derives G (ArithmeticPositiveMonotonicity.included (p 1) R (Succ (p 2))))
 (S:ArithmeticSuperdevelopmentSquareAt.at_source G W D R m L n b x) (H:fields G L [v;z;U;x;F;b;n])
 (SX:derives G (fact R m Substitute [Zero;x;b;z])) (E:derives G (effect p F U v))
 (HF:derives G (pass W D n (binary TLam a b) F)) (HU:derives G (pass W D n x U)):derives G (pass W D n z v).
Proof.
 eapply (ArithmeticSuperdevelopmentBinder.actual _ true W R m D n a b F);[exact M|exact HF|].
 intros K g mv c d shape annotation body;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename.
 pose proof (mv _ E) as EK;rewrite effect_rename in EK.
 pose proof (mv _ SX) as X;rewrite fact_rename in X.
 pose proof (mv _ HU) as A;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in A.
 pose proof (mv _ C) as CK;pose proof (mv _ I) as IK;rewrite ArithmeticPositiveMonotonicity.included_rename in IK.
 pose proof (bounds G g L _ K mv H) as B;cbn [map] in B.
 assert (P:derives K (ArithmeticSuperdevelopmentSubstitutionSquare.point (rename_term g W) (rename_term g D) (rename_term g R) (rename_term g m) (rename_term g n) (rename_term g b) d (rename_term g x) (rename_term g U) (rename_term g z) (rename_term g v))).
 { apply (S K g mv).
   intros [|[|[|[|[|[|[|i]]]]]]] J;try (cbn in J;lia).
   all: try first [exact (B 0 ltac:(cbn;lia))|exact (B 1 ltac:(cbn;lia))|exact (B 2 ltac:(cbn;lia))|exact (B 3 ltac:(cbn;lia))|exact (B 5 ltac:(cbn;lia))|exact (B 6 ltac:(cbn;lia))].
   eapply transitive;[eapply ArithmeticCallBounds.forget_successor,second_bound|].
   eapply left_equality;[exact shape|exact (B 4 ltac:(cbn;lia))].
 }
 eapply imp_elim;[eapply imp_elim;[eapply imp_elim;[eapply imp_elim;[exact P|exact body]|exact A]|exact X]|].
 eapply (ArithmeticSuperdevelopmentTriangleNode.original _ (ren g p));[exact CK|exact IK|eapply lambda_effect;[exact EK|exact shape]].
Qed.
Theorem contractum G p W D R m L n a b x z F U v (M:derives G (ArithmeticSuperdevelopment.model W R m D))
 (C:derives G (Le (Succ (p 2)) m)) (I:derives G (ArithmeticPositiveMonotonicity.included (p 1) R (Succ (p 2))))
 (S:derives G (square W D R m L)) (H:fields G L [v;z;U;x;F;b;n])
 (SX:derives G (fact R m Substitute [Zero;x;b;z])) (E:derives G (effect p F U v))
 (HF:derives G (pass W D n (binary TLam a b) F)) (HU:derives G (pass W D n x U)):derives G (pass W D n z v).
Proof. eapply local;[exact M|exact C|exact I|eapply ArithmeticSuperdevelopmentSquareAt.plain;exact S|exact H|exact SX|exact E|exact HF|exact HU]. Qed.

End ArithmeticSuperdevelopmentTriangleBeta.
Print Assumptions ArithmeticSuperdevelopmentTriangleBeta.lambda_effect.
Print Assumptions ArithmeticSuperdevelopmentTriangleBeta.contractum.
