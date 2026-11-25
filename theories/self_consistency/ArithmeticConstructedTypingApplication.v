(** Construct the destination models and literal application typing from
    source certificates alone. No destination model or root-capacity premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup
 ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticModelCarrier
 ArithmeticRelativeModelCarrier ArithmeticAuxiliaryTypingConstructors ArithmeticTypedModelSyntax ArithmeticTypedModels
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticQuantifierBlocks
 ArithmeticElementaryNormalTypeNaturality ArithmeticElementaryNaturalityBudget
 ArithmeticElementaryTypingApplication ArithmeticElementaryApplicationSyntax.
Module ArithmeticConstructedTypingApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticElementaryApplicationSyntax.ArithmeticElementaryApplicationSyntax.
Definition syntax_cover G Q : derives G (Le (syntax_bound Q) (ArithmeticTypedModelSyntax.syntax_limit (seed Q))).
Proof. eapply transitive;[|apply ArithmeticTypedModelSyntax.syntax_cover];unfold seed;ArithmeticTypedModelSyntax.sum_cover. Defined.
Definition normal_cover G Q : derives G (Le (normal_bound Q) (ArithmeticTypedModelSyntax.normal_limit (seed Q))).
Proof. eapply transitive;[|apply ArithmeticTypedModelSyntax.normal_cover];unfold seed;ArithmeticTypedModelSyntax.sum_cover. Defined.
Definition normal_export G Q R N T J op xs (MQ:derives G (conditions Q))
 (HM:derives G (ArithmeticTypedModelSyntax.point (seed Q) R N T J))
 (HF:derives G (ArithmeticNormalizedFacts.fact (normal_table Q) (Succ (normal_bound Q)) op xs)) :
 derives G (ArithmeticNormalizedFacts.fact N (Succ (ArithmeticTypedModelSyntax.normal_limit (seed Q))) op xs).
Proof.
 exact (ArithmeticRelativeModelCarrier.two_model_fact G _ _ _ _ _ _ _ _ op xs
 (normal_cover G Q) (syntax_cover G Q) (original_model G Q MQ) (and_left _ _ _ HM)
 (normal_model G Q MQ) (and_left _ _ _ (and_right _ _ _ HM)) HF).
Defined.
Definition original_export G Q R N T J op xs (MQ:derives G (conditions Q))
 (HM:derives G (ArithmeticTypedModelSyntax.point (seed Q) R N T J))
 (HF:derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) op xs)) :
 derives G (fact R (Succ (ArithmeticTypedModelSyntax.syntax_limit (seed Q))) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G _ _ _ _ op xs (syntax_cover G Q)
 (original_model G Q MQ) (and_left _ _ _ HM) HF). Defined.
Definition source_head G Q f (HD:derives G (typing_data Q f)) : derives G
 (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [f 0;f 19;binary TApp (f 20) (f 9);f 10]) (head (normal_bound Q))).
Proof.
 pose proof (typing_0 G Q f HD) as HF.
 pose proof (typing_1 G Q f HD) as HU.
 pose proof (typing_4 G Q f HD) as HC.
 assert (BN:derives G (Le (f 0) (normal_bound Q))) by
 exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Typing [f 0;f 19;f 20;binary TPi (f 21) (f 8)] 0 HF).
 assert (BD:derives G (Le (f 19) (normal_bound Q))) by
 exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Typing [f 0;f 19;f 20;binary TPi (f 21) (f 8)] 1 HF).
 assert (BF:derives G (Le (f 20) (normal_bound Q))) by
 exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Typing [f 0;f 19;f 20;binary TPi (f 21) (f 8)] 2 HF).
 assert (BU:derives G (Le (f 9) (normal_bound Q))) by
 exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Typing [f 0;f 19;f 9;f 21] 2 HU).
 assert (BC:derives G (Le (f 10) (normal_bound Q))) by
 exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Typing [f 0;f 19;f 10;unary TSort (f 24)] 2 HC).
 unfold head,ArithmeticNormalizedProgram.query.
 apply pair_monotone;[apply reflexive|apply pair_monotone;[exact BN|apply pair_monotone;[exact BD|]]].
 apply pair_monotone;[apply pair_monotone;[apply reflexive|apply pair_monotone;assumption]|].
 apply pair_monotone;[exact BC|apply reflexive].
Defined.
Definition naturality_inputs G Q f R N T J (HI:derives G (normal_data Q f))
 (HM:derives G (ArithmeticTypedModelSyntax.point (seed Q) R N T J)) :
 derives G (ArithmeticElementaryNormalTypeNaturality.inputs Q (instance Q f R N)).
Proof.
 unfold ArithmeticElementaryNormalTypeNaturality.inputs.
 apply and_intro;[exact (normal_0 G Q f HI)|].
 apply and_intro;[exact (normal_1 G Q f HI)|].
 apply and_intro;[exact (normal_2 G Q f HI)|].
 apply and_intro;[exact (normal_3 G Q f HI)|].
 apply and_intro;[exact (normal_4 G Q f HI)|].
 apply and_intro;[exact (normal_5 G Q f HI)|].
 apply and_intro;[exact (normal_6 G Q f HI)|].
 apply and_intro;[exact (normal_7 G Q f HI)|].
 apply and_intro;[exact (normal_8 G Q f HI)|].
 apply and_intro;[exact (normal_9 G Q f HI)|].
 apply and_intro;[exact (normal_10 G Q f HI)|].
 apply and_intro;[exact (normal_11 G Q f HI)|].
 apply and_intro;[exact (normal_12 G Q f HI)|].
 apply and_intro;[exact (normal_13 G Q f HI)|].
 apply and_intro;[exact (and_left _ _ _ HM)|].
 apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ HM))|].
 rewrite ArithmeticElementaryNaturalityBudget.capacity_fields.
 change (derives G (And (Le (capacity Q) (ArithmeticTypedModelSyntax.syntax_limit (seed Q)))
 (Le (capacity Q) (ArithmeticTypedModelSyntax.normal_limit (seed Q))))).
 apply and_intro;
 [eapply transitive;[|apply ArithmeticTypedModelSyntax.syntax_cover]|
 eapply transitive;[|apply ArithmeticTypedModelSyntax.normal_cover]];
 unfold seed;ArithmeticTypedModelSyntax.sum_cover.
Defined.
Definition typing_inputs G Q f R N T J (MQ:derives G (conditions Q))
 (HD:derives G (typing_data Q f)) (HM:derives G (ArithmeticTypedModelSyntax.point (seed Q) R N T J)) :
 derives G (ArithmeticElementaryTypingApplication.data (instance Q f R N)).
Proof.
 apply and_intro;[exact (normal_export G Q R N T J _ _ MQ HM (typing_0 G Q f HD))|].
 apply and_intro;[exact (normal_export G Q R N T J _ _ MQ HM (typing_1 G Q f HD))|].
 apply and_intro;[exact (normal_export G Q R N T J _ _ MQ HM (typing_2 G Q f HD))|].
 apply and_intro;[exact (normal_export G Q R N T J _ _ MQ HM (typing_3 G Q f HD))|].
 apply and_intro;[exact (normal_export G Q R N T J _ _ MQ HM (typing_4 G Q f HD))|].
 apply and_intro;[exact (normal_export G Q R N T J _ _ MQ HM (typing_5 G Q f HD))|].
 apply and_intro;[exact (normal_export G Q R N T J _ _ MQ HM (typing_6 G Q f HD))|].
 apply and_intro;[exact (original_export G Q R N T J _ _ MQ HM (typing_7 G Q f HD))|].
 apply and_intro;[exact (original_export G Q R N T J _ _ MQ HM (typing_8 G Q f HD))|].
 eapply transitive;[exact (source_head G Q f HD)|].
 eapply transitive;[|apply ArithmeticTypedModelSyntax.normal_cover];unfold seed;ArithmeticTypedModelSyntax.sum_cover.
Defined.
Definition in_models G Q f R N T J (HI:derives G (inputs Q f))
 (HM:derives G (ArithmeticTypedModelSyntax.point (seed Q) R N T J)) : derives G (point Q f R N T J).
Proof.
 pose proof (and_left _ _ _ HI) as HN;pose proof (and_right _ _ _ HI) as HD.
 apply and_intro;[exact HM|].
 exact (ArithmeticElementaryTypingApplication.construct G Q (instance Q f R N)
 (naturality_inputs G Q f R N T J HN HM) (typing_inputs G Q f R N T J (normal_0 G Q f HN) HD HM)).
Defined.
Lemma shifted_models Q : ArithmeticTypedModelSyntax.point (up 4 (seed Q)) (Var 3) (Var 2) (Var 1) (Var 0)=
 ArithmeticTypedModelSyntax.point (seed (up_parameters 4 Q)) (Var 3) (Var 2) (Var 1) (Var 0).
Proof. exact (f_equal (fun W=>ArithmeticTypedModelSyntax.point W (Var 3) (Var 2) (Var 1) (Var 0))
 (seed_rename Q (fun z=>4+z))). Qed.
Definition construct G Q f (HI:derives G (inputs Q f)) : derives G (package Q f).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 (ArithmeticTypedModelSyntax.storage (seed Q)) G _ HI) as PH;
 unfold ArithmeticQuantifierBlocks.raise in PH;rewrite inputs_rename in PH.
 unfold package;eapply ArithmeticBoundedBlockMapping.map_block;
 [|exact (ArithmeticTypedModels.construct G (seed Q))].
 eapply (in_models _ (up_parameters 4 Q) (fun z=>up 4 (f z)) (Var 3) (Var 2) (Var 1) (Var 0));[relax PH|].
 match goal with |-derives ?C _=>exact (eq_rect _ (fun A=>derives C A) (here _ _) _ (shifted_models Q)) end.
Defined.
Definition sentence Q:=ArithmeticQuantifierBlocks.alls 27
 (Imp (inputs (up_parameters 27 Q) (fun z=>Var (26-z))) (package (up_parameters 27 Q) (fun z=>Var (26-z)))).
Definition universal Q : derives [] (sentence Q).
Proof. unfold sentence;do 27 apply all_intro;apply imp_intro,construct,here. Defined.
End ArithmeticConstructedTypingApplication.
Print Assumptions ArithmeticConstructedTypingApplication.construct.
Print Assumptions ArithmeticConstructedTypingApplication.universal.
