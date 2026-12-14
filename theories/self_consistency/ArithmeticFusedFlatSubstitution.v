(** Reverse the single/simultaneous comparison on a retained lambda spine.
    A computed flat zero replacement determines the ordinary sequential
    substitution. Its normal output constructs the sequential worker row. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax ArithmeticWorkerConstructionSetup
 ArithmeticWorkerConstructionSyntax ArithmeticWorkerBodyZeroOutputs ArithmeticWorkerBodyZeroProjection ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroReplaySyntax
 ArithmeticRawReplacementProgram ArithmeticFusedRawEndpoint ArithmeticFusedReverseSubstitution ArithmeticFusedSpineFusion ArithmeticFusedSpineTyping.
Module ArithmeticFusedFlatSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation original:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation renI:=ArithmeticIdentityReplaceSetup.rename_parameters.
Local Abbreviation renP:=ArithmeticWorkerConstructionSetup.rename_parameters.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation fresh:=(unary TVar Zero).
Local Abbreviation common:=ArithmeticFusedSpineTyping.common.
Local Abbreviation rec:=ArithmeticFusedReverseSubstitution.determined.
Local Abbreviation operand:=ArithmeticFusedReverseSubstitution.input.
Local Abbreviation sf N n t u y:=(ArithmeticHereditaryFacts.fact (worker_table N)(Succ(worker_bound N)) SubstituteForm [Zero;Zero;n;t;u;y]).
Local Abbreviation rn:=rename_term.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Definition retained I P N k n F t h v ds:=And (ArithmeticIdentityReplaceSyntax.normal true I (Succ k) t)
 (And (ArithmeticWorkerConstructionSyntax.shifted P (Succ Zero) t h)
 (And (Le h (ArithmeticWorkerConstructionSyntax.range_bound P))
 (And (ArithmeticWorkerBodyZeroOutputs.data (syntax_bound N)(syntax_table N) ds (Succ k) h fresh)
 (replaced (original P) Zero (Succ n)(ext F fresh) t v)))).
Lemma retained_ren I P N k n F t h v ds g:rename_formula g (retained I P N k n F t h v ds)=retained (renI g I)(renP g P)(rename_parameters g N)
 (rn g k)(rn g n)(rn g F)(rn g t)(rn g h)(rn g v)(rn g ds).
Proof. unfold retained;cbn [rename_formula];rewrite ArithmeticIdentityReplaceSyntax.normal_rename,ArithmeticWorkerConstructionSyntax.shifted_rename,
 ArithmeticWorkerConstructionSyntax.range_bound_rename,ArithmeticWorkerBodyZeroOutputs.data_rename,replaced_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition in_table G I P N T k n J E F u w t h v x ds (C:derives G (common I P N k n J E F u w))
 (H:derives G (retained I P N k n F t h v ds)) (R:derives G (replaced N Zero n (ext E u) t x))
 (MT:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (worker_bound N) T)):derives G (rec N v u x).
Proof.
 pose proof (renaming _ _ Datatypes.S C) as c;rewrite ArithmeticFusedSpineTyping.common_ren in c.
 pose proof (renaming _ _ Datatypes.S H) as z;rewrite retained_ren in z.
 pose proof (renaming _ _ Datatypes.S R) as rr;rewrite replaced_rename,ArithmeticBinaryConstructors.binary_rename in rr.
 pose proof (renaming _ _ Datatypes.S MT) as mt;unfold ArithmeticFusedZeroReplaySyntax.raw_model in mt;rewrite ArithmeticRawReplacementProgram.model_rename in mt.
 apply all_intro,imp_intro,imp_intro;apply symmetry.
 eapply (ArithmeticFusedSpineFusion.raw_body_original _ (renI Datatypes.S I)(renP Datatypes.S P)(rename_parameters Datatypes.S N)(shift_term T)
 (shift_term k)(shift_term n)(shift_term J)(shift_term E)(shift_term F)(shift_term u)(shift_term w)(shift_term t)(shift_term h)(shift_term v)(shift_term x)(Var 0)(shift_term ds));
 try solve [apply under,under;get c|apply under,under;get z|apply under,under;exact mt|apply here].
 eapply ArithmeticWorkerBodyZeroProjection.project;[apply under,under;eapply worker_model;pose proof (and_left _ _ _ c) as cmp;get cmp|apply under,under;exact mt|apply under,under;exact rr].
Qed.
Theorem ordinary G I P N k n J E F u w t h v x ds (C:derives G (common I P N k n J E F u w))
 (H:derives G (retained I P N k n F t h v ds)) (R:derives G (replaced N Zero n (ext E u) t x)):derives G (rec N v u x).
Proof.
 apply (ArithmeticFusedRawEndpoint.model G N (worker_bound N));intros K g mv T mt;rewrite ArithmeticFusedReverseSubstitution.determined_ren.
 pose proof (mv _ C) as c;rewrite ArithmeticFusedSpineTyping.common_ren in c.
 pose proof (mv _ H) as z;rewrite retained_ren in z.
 pose proof (mv _ R) as rr;rewrite replaced_rename,ArithmeticBinaryConstructors.binary_rename in rr.
 exact (in_table _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c z rr mt).
Qed.
Theorem sequential G I P N k n J E F u w t h v x ds m dy Id (C:derives G (common I P N k n J E F u w))
 (H:derives G (retained I P N k n F t h v ds)) (R:derives G (replaced N Zero n (ext E u) t x))
 (B:derives G (operand N m dy n Id v u x)):derives G (sf N n v u x).
Proof. exact (ArithmeticFusedReverseSubstitution.run _ _ _ _ _ _ _ _ _ B (ordinary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C H R)). Qed.
End ArithmeticFusedFlatSubstitution.
Print Assumptions ArithmeticFusedFlatSubstitution.sequential.
