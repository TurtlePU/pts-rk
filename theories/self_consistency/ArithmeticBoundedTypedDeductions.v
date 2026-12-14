(** The bounded worker's actual replacement output receives typing from
    a fixed origin derivation. Direct offsets, one-step shifts and worker
    identity are retained; the output typing is constructed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticModelCarrier ArithmeticHereditaryProgram ArithmeticHereditaryNaturalitySetup
 ArithmeticLiftedEnvironmentSyntax ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax
 ArithmeticBoundedWorkerLift ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin ArithmeticOffsetSubstitutionSetup
 ArithmeticOffsetContextData.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedTypedReplacement ArithmeticBoundedWorkerDeductions ArithmeticTypingOffset ArithmeticQuantifierBlocks.
Module ArithmeticBoundedTypedDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax
 ArithmeticBoundedWorkerSetup.ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax.ArithmeticBoundedWorkerSyntax.
Import ArithmeticBoundedTypedReplacement.ArithmeticBoundedTypedReplacement.
Definition worker_at:=up_parameters 63 ArithmeticBoundedWorkerDeductions.parameters_at.
Definition typing_at:=ArithmeticTypingOffset.closed_parameters 15.
Definition sentence:=
 let P:=worker_at in let Q:=typing_at in
 let r:=Var 14 in
 let m:=Var 13 in
 let D:=Var 12 in
 let t:=Var 11 in
 let A:=Var 10 in
 let n:=Var 9 in
 let d:=Var 8 in
 let u:=Var 7 in
 let v:=Var 6 in
 let E:=Var 5 in
 let a:=Var 4 in
 let X:=Var 3 in
 let s:=Var 2 in
 let F:=Var 1 in
 let z:=Var 0 in
 ArithmeticQuantifierBlocks.alls 103
 (Imp (conditions P)
 (Imp (ArithmeticTypingOffsetSetup.conditions Q)
 (Imp (cover P Q)
 (Imp (Eq (ArithmeticTypingOffsetParameters.amount Q) (Succ d))
 (Imp (Eq n (Add m d))
 (Imp (ArithmeticTypingOffsetOrigin.origin Q m D t A)
 (Imp (ArithmeticTypingOffsetOrigin.type_scope Q m A)
 (Imp (ArithmeticTypingOffsetOrigin.offset Q Zero d t u)
 (Imp (ArithmeticTypingOffsetOrigin.offset Q Zero d A v)
 (Imp (ArithmeticOffsetContextData.insertion (ArithmeticTypingOffsetParameters.insert_table Q)
  (Succ (ArithmeticTypingOffsetParameters.context_bound Q)) m D Zero F)
 (Imp (shifted P Zero u z)
 (Imp (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;a;v])
 (Imp (source_environment P n E)
 (Imp (ArithmeticBoundedWorkerLift.envshift P E X)
 (Imp (rooted P n E (lifted X))
 (Imp (Le s (range_bound P))
 (Imp (shifted P Zero a s)
 (result P Q r (Succ n) (lifted X) s F t A z v)))))))))))))))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 103 apply all_intro;do 17 apply imp_intro.
 eapply (lift_entry _ worker_at typing_at (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));
 [do 16 apply under;apply here|do 15 apply under;apply here|do 14 apply under;apply here|do 13 apply under;apply here|do 12 apply under;apply here|do 11 apply under;apply here|do 10 apply under;apply here|do 9 apply under;apply here|do 8 apply under;apply here|do 7 apply under;apply here|do 6 apply under;apply here|do 5 apply under;apply here|do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|do 1 apply under;apply here|apply here].
Defined.
End ArithmeticBoundedTypedDeductions.
Print Assumptions ArithmeticBoundedTypedDeductions.universal.
