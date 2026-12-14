(** A hereditary result at rank q can introduce a lambda only at classifier
    grade at most q. The returned classifier has its original sort, so a
    rank-zero computation cannot introduce a functional head. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment
 ArithmeticTypedEnvironmentCarrier ArithmeticTypedShiftLambda ArithmeticTypedReplacementSyntax ArithmeticTypingFunctionality ArithmeticNaturalFunctionality
 ArithmeticFusedReturnedClassifier ArithmeticFusedBinderAssembly ArithmeticFusedZeroTypedApplication ArithmeticHereditaryFunctionality ArithmeticFusedRetainedLambda.
Module ArithmeticFusedReturnedDescent.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation sort:=(unary TSort).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation grd:=ArithmeticFusedBinderAssembly.grade.
Local Abbreviation point:=ArithmeticFusedZeroTypedApplication.point.
Local Abbreviation res P N Q B:=(ArithmeticTypedReplacementSyntax.result P Q B (worker_bound N) (worker_table N)).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|assumption|exact tt].
Definition grade_limit G Q k C A c j q (M:derives G (conditions Q)) (T:derives G (typing Q k C A (sort c)))
 (N:derives G (grd Q c j)) (L:derives G (classified Q q k C A)):derives G (Le j q).
Proof.
 pose (B:=range Q);pose proof (push 2 B G _ M) as mm;unfold raise in mm;rewrite conditions_rename in mm.
 pose proof (push 2 B G _ T) as tt;unfold raise in tt;rewrite typing_rename,ArithmeticArgumentPruning.unary_rename in tt.
 pose proof (push 2 B G _ N) as nn;unfold raise,grd in nn;rewrite ArithmeticCheckerFacts.fact_rename in nn.
 eapply (eliminate 2 B);[|exact L];match goal with |-derives (?I::?K) _=>pose (J:=I::K);pose (here0:=here K I) end.
 pose (P:=up_parameters 2 Q).
 assert (ec:derives J (Eq (Var 1) (up 2 c))) by (eapply ArithmeticTypingFunctionality.grade_unique;
 [apply under;exact (original_model _ P mm)|apply under;exact (normal_model _ P mm)|get here0|apply under;exact tt]).
 assert (hc:derives J (grd P (up 2 c)(Var 0))) by (eapply ArithmeticFactTransport.transport;[|exact (ltac:(get here0):derives J (grd P (Var 1)(Var 0)))];eqs).
 eapply left_equality;[eapply ArithmeticNaturalFunctionality.natural_unique;[apply under;exact (original_model _ P mm)|exact hc|apply under;exact nn]|get here0].
Qed.
Definition changed_point G P N Q q k C n D E t T a b y Y (MN:derives G (conditions N))
 (R:derives G (replaced N q n E t (lam a b))) (U:derives G (point P N Q q k C n D E t T y Y)) (NL:derives G (Not (lambda t))):
 derives G (classified P q k C T).
Proof.
 assert (eq:derives G (Eq (lam a b) y)) by (eapply (ArithmeticHereditaryFunctionality.replace_unique _ (ArithmeticFusedBinderAssembly.worker N));
 [exact (ArithmeticFusedBinderAssembly.functional _ _ MN)|exact R|get U]).
 eapply imp_elim;[eapply imp_elim;[do 4 eapply and_right;exact U|exact NL]|].
 eapply ArithmeticTypedShiftLambda.shape_equal;[exact eq|apply ArithmeticTypedEnvironment.lambda_intro].
Qed.
Definition changed G P N Q B q k C n D E t T a b (MN:derives G (conditions N))
 (R:derives G (replaced N q n E t (lam a b))) (U:derives G (res P N Q B q k C n D E t T)) (NL:derives G (Not (lambda t))):
 derives G (classified P q k C T).
Proof.
 pose proof (push 2 B G _ MN) as mm;unfold raise in mm;rewrite conditions_rename in mm.
 pose proof (push 2 B G _ R) as rr;unfold raise in rr;rewrite replaced_rename,ArithmeticBinaryConstructors.binary_rename in rr.
 pose proof (push 2 B G _ NL) as nn;unfold raise,Not in nn;cbn [rename_formula] in nn;rewrite lambda_rename in nn.
 eapply (eliminate 2 B);[|exact U];unfold raise;rewrite classified_rename.
 eapply (changed_point _ (up_parameters 2 P) (up_parameters 2 N) (up_parameters 2 Q));[apply under;exact mm|apply under;exact rr|apply here|apply under;exact nn].
Qed.
Theorem descent G P N Q B q k C n D E t T c j a b V (MP:derives G (conditions P)) (MN:derives G (conditions N)) (MQ:derives G (conditions Q))
 (BS:derives G (Le (syntax_bound P)(syntax_bound Q))) (BN:derives G (Le (normal_bound P)(normal_bound Q)))
 (ST:derives G (typing Q k C T (sort c))) (NC:derives G (grd Q c j))
 (R:derives G (replaced N q n E t (lam a b))) (RV:derives G (replaced N q n E T V))
 (U:derives G (res P N Q B q k C n D E t T)) (UC:derives G (res P N Q B q k C n D E T (sort c))):
 derives G (Or (lambda t) (And (Le j q) (classified Q q n D V))).
Proof.
 pose proof (ArithmeticFusedReturnedClassifier.sorted _ _ _ _ _ _ _ _ _ _ _ _ _ _ MN UC RV) as tv.
 eapply or_elim;[apply (classical _ (lambda t))|apply or_left,here|apply or_right].
 assert (cl:derives (Not (lambda t)::G) (classified Q q k C T)) by (eapply (ArithmeticTypedEnvironmentCarrier.class_inclusion _ P Q);
 [apply under;exact MP|apply under;exact MQ|apply under;exact BS|apply under;exact BN|eapply (changed _ P N Q B);[apply under;exact MN|apply under;exact R|apply under;exact U|apply here]]).
 assert (j0:derives (Not (lambda t)::G) (Le j q)) by (eapply grade_limit;[apply under;exact MQ|apply under;exact ST|apply under;exact NC|exact cl]).
 apply and_intro;[exact j0|eapply ArithmeticTypedEnvironment.class_intro;[apply under;exact NC|exact j0|apply under;exact tv]].
Qed.
Theorem zero_origin G P N Q B k C n D E t T c j a b V (MP:derives G (conditions P)) (MN:derives G (conditions N)) (MQ:derives G (conditions Q))
 (BS:derives G (Le (syntax_bound P)(syntax_bound Q))) (BN:derives G (Le (normal_bound P)(normal_bound Q)))
 (ST:derives G (typing Q k C T (sort c))) (NC:derives G (grd Q c j))
 (R:derives G (replaced N Zero n E t (lam a b))) (RV:derives G (replaced N Zero n E T V))
 (U:derives G (res P N Q B Zero k C n D E t T)) (UC:derives G (res P N Q B Zero k C n D E T (sort c))):derives G (lambda t).
Proof.
 pose proof (ArithmeticFusedReturnedClassifier.exact_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MN U R RV) as ty.
 eapply or_elim;[exact (descent _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MP MN MQ BS BN ST NC R RV U UC)|apply here|apply false_elim].
 eapply ArithmeticFusedRetainedLambda.impossible;[apply under;exact MQ|apply under;exact ty|eapply and_right;apply here].
Qed.
End ArithmeticFusedReturnedDescent.
Print Assumptions ArithmeticFusedReturnedDescent.descent.
Print Assumptions ArithmeticFusedReturnedDescent.zero_origin.
