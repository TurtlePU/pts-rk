(** A selected codomain that is a sort, or the variable bound by the
    application, re-enters with its original sort at every history length. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticConstructorInversion ArithmeticCheckerInversion ArithmeticArgumentPruning ArithmeticHornCases ArithmeticClauseArguments ArithmeticOperationLeaves
 ArithmeticFormulaActions ArithmeticFactTransport ArithmeticSourceBetaSort ArithmeticSourceBetaSelectedVariable ArithmeticSelectedVariableClassifier ArithmeticSelectedSubstitutionLeaves
 ArithmeticTypingContext ArithmeticTypingLeafValues ArithmeticSortEndpointTyping ArithmeticTypedSourceParallelContractum ArithmeticParallelPassObservation ArithmeticTypedSourceTransfer
 ArithmeticAuxiliaryTypingConstructors ArithmeticTermTowerBounds.
Module ArithmeticSelectedCodomainLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation var:=(unary TVar).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation ty:=ArithmeticNormalizedProgram.Typing.
Local Abbreviation raw P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation incl:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Ltac fields:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition sorted P n D z b:=And (typing P n D z (srt b))(normal P n z).
Definition shift_sort_output : plan Shift 2 TSort (selected Shift) [shift_sort].
Proof. unfold selected;ArithmeticConstructorInversion.build_plan. Defined.
Definition sort_input G W T h k t a (M:derives G (model W T h)) (H:derives G (fact T h Shift [k;t;srt a])):derives G (Eq t (srt a)).
Proof.
 eapply ArithmeticHornCases.run;[|exact (ArithmeticArgumentPruning.checker G Shift 2 TSort [shift_sort] shift_sort_output W T h [k;t;srt a] a eq_refl M H)].
 split;[|exact tt];exact (copy_branch shift_sort G W T h Shift [Var 0;srt (Var 1);srt (Var 1)] [k;t;srt a] 1 2 eq_refl eq_refl).
Defined.
Theorem variable G P Q q n D A C x b c L r z (MP:derives G (conditions P)) (I:derives G (incl P Q)) (F:derives G (frame q))
 (TC:derives G (typing P (Succ n)(ext D A) C (srt b))) (TX:derives G (typing P n D x A)) (NX:derives G (normal P n x))
 (E:derives G (Eq C (var c))) (V:derives G (raw P Natural [c;Zero])) (H:derives G (next q n C x L r z)):derives G (sorted Q n D z b).
Proof.
 assert (vc:derives G (typing P (Succ n)(ext D A)(var c)(srt b))) by (eapply ArithmeticFactTransport.transport;[|exact TC];fields).
 pose proof (ArithmeticSelectedVariableClassifier.variable_shift G P n D A c (srt b) MP V vc) as sh.
 pose proof (sort_input _ _ _ _ _ _ _ (original_model _ _ MP) sh) as ca.
 pose proof (ArithmeticSourceBetaSelectedVariable.subject G P q n C c x L r z MP F E V NX H) as zx;pose proof (symmetry _ _ _ zx) as xz.
 apply and_intro;eapply ArithmeticFactTransport.transport;[|exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ty _ I TX)| |exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ I NX)];fields.
Qed.
Theorem sort_value G P Q q W n D A C x b a L r z (MP:derives G (conditions P)) (MQ:derives G (conditions Q)) (I:derives G (incl P Q)) (F:derives G (frame q))
 (RW:derives G (Le (normal_bound P) W)) (BS:derives G (Le (iterate 256 W)(syntax_bound Q))) (BN:derives G (Le (iterate 256 W)(normal_bound Q)))
 (TC:derives G (typing P (Succ n)(ext D A) C (srt b))) (TX:derives G (typing P n D x A)) (E:derives G (Eq C (srt a)))
 (H:derives G (next q n C x L r z)):derives G (And (Eq z (srt a)) (sorted Q n D z b)).
Proof.
 assert (sc:derives G (typing P (Succ n)(ext D A)(srt a)(srt b))) by (eapply ArithmeticFactTransport.transport;[|exact TC];fields).
 pose proof (ArithmeticTypingLeafValues.sort_value _ _ _ _ _ _ _ _ _ _ (normal_model _ _ MP) sc) as ca.
 pose proof (ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ MP) TX) as wf0.
 pose proof (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Wf _ I wf0) as wf.
 pose (bound:=ArithmeticAuxiliaryTypingConstructors.auxiliary_field G (normal_bound P) (normal_table P) ty [n;D;x;A]).
 pose proof (ArithmeticSortEndpointTyping.funding G Q P W n D a MQ MP BS BN (transitive _ _ _ _ (bound 0 TX) RW)(transitive _ _ _ _ (bound 1 TX) RW)
 (transitive _ _ _ _ (ArithmeticSourceBetaSort.code _ _ _ _ _ _ sc) RW)) as paid.
 pose proof (ArithmeticSortEndpointTyping.any_context _ _ _ _ _ _ _ _ _ paid wf sc) as typed.
 pose proof (ArithmeticSourceBetaSort.pinned G Q q n C a x L r z MQ F E (and_right _ _ _ typed) H) as za;pose proof (symmetry _ _ _ za) as az.
 apply and_intro;[exact za|];apply and_intro;eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ typed)| |exact (and_right _ _ _ typed)];fields.
Qed.
Theorem sort G P Q q W n D A C x b a L r z (MP:derives G (conditions P)) (MQ:derives G (conditions Q)) (I:derives G (incl P Q)) (F:derives G (frame q))
 (RW:derives G (Le (normal_bound P) W)) (BS:derives G (Le (iterate 256 W)(syntax_bound Q))) (BN:derives G (Le (iterate 256 W)(normal_bound Q)))
 (TC:derives G (typing P (Succ n)(ext D A) C (srt b))) (TX:derives G (typing P n D x A)) (E:derives G (Eq C (srt a)))
 (H:derives G (next q n C x L r z)):derives G (sorted Q n D z b).
Proof. eapply and_right;exact (sort_value G P Q q W n D A C x b a L r z MP MQ I F RW BS BN TC TX E H). Qed.
End ArithmeticSelectedCodomainLeaves.
Print Assumptions ArithmeticSelectedCodomainLeaves.variable.
Print Assumptions ArithmeticSelectedCodomainLeaves.sort.
