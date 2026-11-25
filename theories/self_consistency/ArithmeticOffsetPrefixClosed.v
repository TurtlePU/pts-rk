(** Literal closed EA interfaces for actual prefix construction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticOffsetContextData ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetInsertion ArithmeticTypedOffsetPrefix ArithmeticTypingOffsetParameters ArithmeticStandardOffsetSetup ArithmeticHeadOffsetSetup ArithmeticWeakOffsetSetup ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup.
Module ArithmeticOffsetPrefixClosed.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup.
Definition closed_parameters (z:nat) : parameters:=
 ArithmeticTypingOffsetParameters.TypingOffsetParameters (ArithmeticStandardOffsetSetup.StandardOffsetParameters (ArithmeticHeadOffsetSetup.HeadOffsetParameters (ArithmeticWeakOffsetSetup.WeakOffsetParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var (z+47)) (Var (z+46)) (Var (z+45)) (Var (z+44)) (Var (z+43))) (Var (z+42)) (Var (z+41)) (Var (z+40)) (Var (z+39)) (Var (z+38)) (Var (z+37)) (Var (z+36)) (Var (z+35)) (Var (z+34)) (Var (z+33)) (Var (z+32)) (Var (z+31)) (Var (z+30)) (Var (z+29)) (Var (z+28)) (Var (z+27)) (Var (z+26))) (Var (z+25)) (Var (z+24)) (Var (z+23))) (Var (z+22)) (Var (z+21)) (Var (z+20))) (Var (z+19)) (Var (z+18)) (Var (z+17)) (Var (z+16)) (Var (z+15)) (Var (z+14)) (Var (z+13)) (Var (z+12))) (Var (z+11)) (Var (z+10)) (Var (z+9)) (Var (z+8)) (Var (z+7)) (Var (z+6)) (Var (z+5)) (Var (z+4)) (Var (z+3)) (Var (z+2)) (Var (z+1)) (Var (z+0)).
Definition insertion_universal : derives [] (ArithmeticQuantifierBlocks.alls 53
 (Imp (conditions (closed_parameters 5)) (
 Imp (Eq (amount (closed_parameters 5)) (Succ Zero)) (
 Imp (fact (src_aux (closed_parameters 5)) (Succ (src_bound (closed_parameters 5))) (slot Typing) [(Var 4);(Var 3);(Var 2);unary TSort (Var 1)]) (
 Imp (fact (src_aux (closed_parameters 5)) (Succ (src_bound (closed_parameters 5))) (slot Normal) [(Var 4);(Var 2)]) (
 Imp (fact (src_original (closed_parameters 5)) (Succ (src_bound (closed_parameters 5))) Natural [(Var 1);(Var 0)]) (
 ArithmeticOffsetContextData.insertion (insert_table (closed_parameters 5)) (Succ (context_bound (closed_parameters 5))) (Var 4) (Var 3) Zero (binary GExtend (Var 3) (Var 2))))))))).
Proof. do 53 apply all_intro;do 5 apply imp_intro;
 eapply (ArithmeticTypingOffsetInsertion.construct _ (closed_parameters 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));
 [apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Defined.
Definition initial_universal : derives [] (ArithmeticQuantifierBlocks.alls 50
 (Imp (conditions (closed_parameters 2)) (
 Imp (fact (src_aux (closed_parameters 2)) (Succ (src_bound (closed_parameters 2))) (slot Wf) [(Var 1);(Var 0)]) (
 ArithmeticTypedOffsetPrefix.state (closed_parameters 2) (Var 1) (Var 0) Zero (Var 0))))).
Proof. do 50 apply all_intro;do 2 apply imp_intro;
 eapply (ArithmeticTypedOffsetPrefix.initial _ (closed_parameters 2) (Var 1) (Var 0));
 [apply under,here|apply here]. Defined.
Definition extension_universal : derives [] (ArithmeticQuantifierBlocks.alls 57
 (Imp (conditions (closed_parameters 9)) (
 Imp (Le (Succ (Var 6)) (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions (closed_parameters 9)))) (
 Imp (fact (scope_table (closed_parameters 9)) (Succ (scope_bound (closed_parameters 9))) Context [(Var 8);(Var 7)]) (
 Imp (ArithmeticTypedOffsetPrefix.state (closed_parameters 9) (Var 8) (Var 7) (Var 6) (Var 5)) (
 Imp (model (Var 1) (Var 0) (Succ (Var 1))) (
 Imp (Le (Var 1) (context_bound (closed_parameters 9))) (
 Imp (fact (Var 0) (Succ (Var 1)) Scope [Add (Var 8) (Var 6);(Var 4)]) (
 Imp (fact (out_aux (closed_parameters 9)) (Succ (out_aux_bound (closed_parameters 9))) (slot Typing) [Add (Var 8) (Var 6);(Var 5);(Var 4);unary TSort (Var 3)]) (
 Imp (fact (out_aux (closed_parameters 9)) (Succ (out_aux_bound (closed_parameters 9))) (slot Normal) [Add (Var 8) (Var 6);(Var 4)]) (
 Imp (fact (out_original (closed_parameters 9)) (Succ (out_bound (closed_parameters 9))) Natural [(Var 3);(Var 2)]) (
 Imp (Le (binary GExtend (Var 5) (Var 4)) (ArithmeticOffsetContextData.seed (contexts (closed_parameters 9)))) (
 ArithmeticTypedOffsetPrefix.state (closed_parameters 9) (Var 8) (Var 7) (Succ (Var 6)) (binary GExtend (Var 5) (Var 4))))))))))))))).
Proof. do 57 apply all_intro;do 11 apply imp_intro;
 eapply (ArithmeticTypedOffsetPrefix.extension _ (closed_parameters 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));
 [apply under,under,under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,here|apply under,under,under,under,under,here|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Defined.
Definition realize_universal : derives [] (ArithmeticQuantifierBlocks.alls 51
 (Imp (conditions (closed_parameters 3)) (
 Imp (fact (scope_table (closed_parameters 3)) (Succ (scope_bound (closed_parameters 3))) Context [(Var 2);(Var 1)]) (
 Imp (ArithmeticTypedOffsetPrefix.state (closed_parameters 3) (Var 2) (Var 1) (amount (closed_parameters 3)) (Var 0)) (
 Imp (Le (Var 0) (ArithmeticOffsetContextData.seed (contexts (closed_parameters 3)))) (
 ArithmeticOffsetContextData.insertion (insert_table (closed_parameters 3)) (Succ (context_bound (closed_parameters 3))) (Var 2) (Var 1) Zero (Var 0))))))).
Proof. do 51 apply all_intro;do 4 apply imp_intro;
 eapply (ArithmeticTypedOffsetPrefix.realize _ (closed_parameters 3) (Var 2) (Var 1) (Var 0));
 [apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Defined.
End ArithmeticOffsetPrefixClosed.
Print Assumptions ArithmeticOffsetPrefixClosed.insertion_universal.
Print Assumptions ArithmeticOffsetPrefixClosed.initial_universal.
Print Assumptions ArithmeticOffsetPrefixClosed.extension_universal.
Print Assumptions ArithmeticOffsetPrefixClosed.realize_universal.
