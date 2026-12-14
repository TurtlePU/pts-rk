(** Recover the two actual grade codes at any typed lambda call. The new
    operand is strictly lower and the codomain grade may stay level. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticProjectedBinderWeakening ArithmeticSourceBinderOffsets
 ArithmeticWorkerBodyParallelResetGrade ArithmeticFusedZeroHead ArithmeticFusedZeroFrameWitnesses ArithmeticFusedOuterSourceSelect ArithmeticTypedProductGrades
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.
Module ArithmeticFusedHigherLambdaDescent.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation one:=(Succ Zero). Local Abbreviation two:=(Succ one). Local Abbreviation rn:=rename_term.
Local Abbreviation arg:=ArithmeticSourceBinderOffsets.input. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation work:=ArithmeticFusedOuterSourceSelect.work. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Definition open_call G P n D x T s r A t U Z (mp:derives G (conditions P))(source:derives G (arg P n D x T s r))
 (head:derives G (Eq x (lam A t)))(tu:derives G (typing P n D U A))(nu:derives G (nf P n U))
 (use:forall J f C a av c cv,mv G J f->derives J (Eq (rn f T)(pi (rn f A) C))->
 derives J (arg (rename_parameters f P)(rn f n)(rn f D)(rn f U)(rn f A)a av)->derives J (ArithmeticTypedProductGrades.bounds av cv (rn f r))->
 derives J (ArithmeticCheckerFacts.fact (syntax_table (rename_parameters f P)) (Succ (syntax_bound (rename_parameters f P))) Natural [c;cv])->
 derives J (work true (rename_parameters f P)(rn f n)(rn f D)(rn f A)(rn f t)C c)->derives J (rename_formula f Z)):
 derives G Z.
Proof.
 pose (pair:=and_left _ _ _ source). pose (decl:=and_left _ _ _ (and_right _ _ _ source)).
 assert (tx:derives G (typing P n D (lam A t) T)) by (eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ pair)];repeat first [split|apply eq_reflexivity|exact head|exact tt]).
 assert (nx:derives G (nf P n (lam A t))) by (eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ pair)];repeat first [split|apply eq_reflexivity|exact head|exact tt]).
 pose (cl:=ArithmeticTypedEnvironment.class_intro G P r n D T s r (and_right _ _ _ (and_right _ _ _ source)) (reflexive G r) (and_left _ _ _ decl)).
 pose (rows:=ArithmeticWorkerBodyParallelResetGrade.graded G P n D A t T r mp nx tx cl).
 assert (na:derives G (nf P n A)) by (exact (and_left _ _ _ (ArithmeticFusedZeroHead.children G P ArithmeticBinaryConstructors.LamNode n A t mp nx))).
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 5);[|exact rows];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?F::?ctx) _=>pose (move:=ArithmeticFusedZeroFrameWitnesses.raised 5 (normal_bound P) G F);pose (given:=here ctx F) end.
 pose proof (move _ tu) as argty;rewrite typing_rename in argty. pose proof (move _ nu) as argnf;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in argnf.
 pose proof (move _ na) as domain;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in domain.
 eapply (use _ _ (Var 4)(Var 3)(Var 2)(Var 1)(Var 0));[exact move|field given| |field given|field given|].
 - apply and_intro;[apply and_intro;assumption|apply and_intro;[apply and_intro;[field given|exact domain]|field given]].
 - apply and_intro;apply and_intro;field given.
Defined.
End ArithmeticFusedHigherLambdaDescent.
Print Assumptions ArithmeticFusedHigherLambdaDescent.open_call.
