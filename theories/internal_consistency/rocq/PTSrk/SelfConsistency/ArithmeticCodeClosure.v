(** Recover literal Code certificates in a prescribed model from an
    arbitrary source model, then close them under annotated constructors.
    Only the actual constructed code controls destination capacity. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticPairDeductions ArithmeticTreeCodes ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticSerializationBounds ArithmeticSerializationSyntax ArithmeticSerializationStructural ArithmeticBinarySerializationRecoverySyntax ArithmeticBinarySerializationRecovery.
Module ArithmeticCodeClosure.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCallBounds.ArithmeticCallBounds ArithmeticPairDeductions.ArithmeticPairDeductions ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSerializationBounds.ArithmeticSerializationBounds ArithmeticSerializationSyntax.ArithmeticSerializationSyntax ArithmeticSerializationStructural.ArithmeticSerializationStructural ArithmeticBinarySerializationRecoverySyntax.ArithmeticBinarySerializationRecoverySyntax.
Definition code_step G B R W T t (MS:derives G (model B R (Succ B)))
 (MT:derives G (model W T (Succ W))) (HC:derives G (Le (limit t) W)) :
 branch code_bridge G B R (Succ B) (invoke Code [t]) (certificate W T t).
Proof.
 pose proof (push 3 B G _ MS) as PS;unfold raise in PS;rewrite model_rename in PS.
 pose proof (push 3 B G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 3 B G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 unfold branch;change (derives (matrix code_bridge R (Succ B) (invoke Code [t])::context 3 B G)
 (raise 3 (certificate W T t))).
 unfold raise;rewrite certificate_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C code_bridge R (Succ B) Code [Var 0] [t] 0 eq_refl (here _ _)) as HE;
 pose proof (premise C code_bridge R (Succ B) (invoke Code [t]) 0 Binary [Var 0;Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HF end.
 cbn [nth] in HE.
 eapply input_equal;[exact HE|].
 eapply ArithmeticBinarySerializationRecovery.recover;[relax PS|relax PT|exact HF|].
 eapply capacity_equal;[apply symmetry;exact HE|relax PC].
Defined.
Definition serialize G B R W T t (MS:derives G (model B R (Succ B)))
 (MT:derives G (model W T (Succ W))) (HF:derives G (fact R (Succ B) Code [t]))
 (HC:derives G (Le (limit t) W)) : derives G (certificate W T t).
Proof.
 eapply checker;[|exact MS|eapply and_left;exact HF|eapply and_right;exact HF].
 change (branches [code_bridge] G B R (Succ B) (invoke Code [t]) (certificate W T t)).
 split;[exact (code_step G B R W T t MS MT HC)|exact tt].
Defined.
Definition recover G B R W T t (MS:derives G (model B R (Succ B)))
 (MT:derives G (model W T (Succ W))) (HF:derives G (fact R (Succ B) Code [t]))
 (HC:derives G (Le (limit t) W)) : derives G (fact T (Succ W) Code [t]).
Proof. apply certificate_code;[exact MT|exact HC|exact (serialize G B R W T t MS MT HF HC)]. Defined.
Definition binary G tag B R W T a b (MS:derives G (model B R (Succ B)))
 (MT:derives G (model W T (Succ W))) (HA:derives G (fact R (Succ B) Code [a]))
 (HB:derives G (fact R (Succ B) Code [b]))
 (HC:derives G (Le (limit (ArithmeticCheckerProgram.binary tag a b)) W)) :
 derives G (fact T (Succ W) Code [ArithmeticCheckerProgram.binary tag a b]).
Proof.
 apply certificate_code;[exact MT|exact HC|].
 apply binary_certificate;[exact MT|exact HC| |].
 - eapply serialize;[exact MS|exact MT|exact HA|].
   eapply transitive;[apply limit_monotone,forget_successor,first_bound|exact HC].
 - eapply serialize;[exact MS|exact MT|exact HB|].
   eapply transitive;[apply limit_monotone,forget_successor,second_bound|exact HC].
Defined.
Definition extension G W T E A (MT:derives G (model W T (Succ W)))
 (HE:derives G (fact T (Succ W) Code [E])) (HA:derives G (fact T (Succ W) Code [A]))
 (HC:derives G (Le (limit (ArithmeticCheckerProgram.binary GExtend E A)) W)) :
 derives G (fact T (Succ W) Code [ArithmeticCheckerProgram.binary GExtend E A]).
Proof. exact (binary G GExtend W T W T E A MT MT HE HA HC). Defined.
Definition universal : derives [] (All (All (All (All (All (All (Imp (model (Var 5) (Var 4) (Succ (Var 5))) (Imp (model (Var 3) (Var 2) (Succ (Var 3))) (Imp (fact (Var 4) (Succ (Var 5)) Code [(Var 1)]) (Imp (fact (Var 4) (Succ (Var 5)) Code [(Var 0)]) (Imp (Le (limit (ArithmeticCheckerProgram.binary GExtend (Var 1) (Var 0))) (Var 3)) (fact (Var 2) (Succ (Var 3)) Code [(ArithmeticCheckerProgram.binary GExtend (Var 1) (Var 0))])))))))))))).
Proof. do 6 apply all_intro;do 5 apply imp_intro;eapply (binary _ GExtend (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));
 [apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
End ArithmeticCodeClosure.
Print Assumptions ArithmeticCodeClosure.serialize.
Print Assumptions ArithmeticCodeClosure.recover.
Print Assumptions ArithmeticCodeClosure.binary.
Print Assumptions ArithmeticCodeClosure.extension.
Print Assumptions ArithmeticCodeClosure.universal.
