(** A finite observer of an earlier functional result needs only the ordinary
    typed substitution environment. The needed binder frames are constructed
    internally within the established zero-worker allowance. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticBoundedBlockMapping ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticNormalizedProgram ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceSubstitutionExposure
 ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroInitialFrame ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroReset
 ArithmeticFusedZeroTotality ArithmeticFusedReturnedFrameChoice ArithmeticFusedReturnedProduct ArithmeticFusedReturnedOrigin ArithmeticFusedReturnedSpine
 ArithmeticFusedReturnedApplication ArithmeticJointStructuralCases ArithmeticJointApplicationAssembly ArithmeticFusedBinderAssembly.
Module ArithmeticFusedObservedReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module R:=ArithmeticFusedReturnedOrigin.ArithmeticFusedReturnedOrigin.
Module F:=ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax.
Module W:=ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves.
Module A:=ArithmeticFusedReturnedApplication.ArithmeticFusedReturnedApplication.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation sort:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation rn:=rename_term.
Local Abbreviation layout:=ArithmeticFusedZeroFrameProvider.layout.
Local Abbreviation rel:=ArithmeticFusedReturnedFrameChoice.input.
Local Abbreviation obs:=ArithmeticFusedZeroReset.observation.
Local Abbreviation graded:=ArithmeticFusedReturnedProduct.grades.
Local Abbreviation grd:=ArithmeticFusedBinderAssembly.grade.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition grades G S J Q n D X Z a i b j (M:derives G (obs S Q J)) (H:derives G (graded Q n D X Z a i b j)):
 derives G (graded J n D X Z a i b j).
Proof. pose proof (and_left _ _ _ H) as dom;pose proof (and_right _ _ _ H) as cod.
 apply and_intro;apply and_intro;first [eapply (ArithmeticJointApplicationAssembly.normal_fact _ Q J ArithmeticNormalizedProgram.Typing);
 first [get M|get dom|get cod]|eapply (ArithmeticJointStructuralCases.original_fact _ Q J Natural);first [get M|get dom|get cod]].
Qed.
Definition lift_result G O S J Q k C n D A t T r X Z (M:derives G (obs S Q J)) (H:derives G (R.result O Q k C n D A t T r X Z)):derives G (R.result O J k C n D A t T r X Z).
Proof. pose proof (push 5 (normal_bound O) G _ M) as m;unfold raise in m;rewrite ArithmeticFusedZeroReset.observation_ren in m.
 unfold R.result;eapply (ArithmeticBoundedBlockMapping.map_block 5 (normal_bound O));[|exact H].
 apply and_intro;[eapply and_left;apply here|eapply (grades _ (up_parameters 5 S) (up_parameters 5 J)(up_parameters 5 Q));[apply under;exact m|eapply and_right;apply here]].
Qed.
Lemma located_ren O Q k C n D t T r X Z A body f:rename_formula f (R.located O Q k C n D t T r X Z A body)=R.located (rename_parameters f O)(rename_parameters f Q)
 (rn f k)(rn f C)(rn f n)(rn f D)(rn f t)(rn f T)(rn f r)(rn f X)(rn f Z)(rn f A)(rn f body).
Proof. unfold R.located;cbn [rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename,R.result_ren;reflexivity. Qed.
Lemma origin_ren O Q k C n D t T r X Z f:rename_formula f (R.origin O Q k C n D t T r X Z)=R.origin (rename_parameters f O)(rename_parameters f Q)
 (rn f k)(rn f C)(rn f n)(rn f D)(rn f t)(rn f T)(rn f r)(rn f X)(rn f Z).
Proof. unfold R.origin;rewrite ArithmeticBoundedClauseSyntax.block_rename,located_ren,!up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Definition lift_origin G O S J Q k C n D t T r X Z (M:derives G (obs S Q J)) (H:derives G (R.origin O Q k C n D t T r X Z)):derives G (R.origin O J k C n D t T r X Z).
Proof. pose proof (push 2 t G _ M) as m;unfold raise in m;rewrite ArithmeticFusedZeroReset.observation_ren in m.
 unfold R.origin;eapply (ArithmeticBoundedBlockMapping.map_block 2 t);[|exact H].
 apply and_intro;[eapply and_left;apply here|apply and_intro;[eapply and_left;eapply and_right;apply here|]].
 eapply (lift_result _ (up_parameters 2 O)(up_parameters 2 S)(up_parameters 2 J)(up_parameters 2 Q));[apply under;exact m|do 2 eapply and_right;apply here].
Qed.
Theorem at_frame G O S w v k C t T c j a b X Z J
 (L:=layout O S w) (N:=F.terminal L) (Q:=F.destination L) (H:R.frame G O S w v k C)
 (M:derives G (obs N Q J)) (TY:derives G (typing O k C t T)) (NO:derives G (nf O k t)) (ST:derives G (typing O k C T (sort c))) (NC:derives G (grd O c j))
 (RT:derives G (replaced J Zero (v 12)(v 14) t (lam a b))) (TP:derives G (typing J (v 12)(v 13)(lam a b)(pi X Z))):
 derives G (R.origin O J k C (v 12)(v 13) t T j X Z).
Proof.
 pose proof (ArithmeticFusedZeroTotality.total G O S w (R.models H) (R.supply H) v k C t T (R.bounded H) TY
 (ArithmeticFusedZeroInitialFrame.normalized G O S w (R.models H) k t NO) (R.current H)) as out.
 pose proof (A.term_result G (F.classes L) N Q J (F.width L) Zero k C (v 12)(v 13)(v 14) t T (lam a b)
 ltac:(get M) ltac:(get M) ltac:(get M) ltac:(get M) RT out) as small.
 pose proof (A.observed G (F.classes L) N Q J (F.width L) Zero k C (v 12)(v 13)(v 14) t T (lam a b)(pi X Z)
 ltac:(get M) ltac:(get M) ltac:(get M) ltac:(get M) ltac:(get M) small TP out) as rc.
 exact (lift_origin _ O N J Q _ _ _ _ _ _ _ _ _ M (ArithmeticFusedReturnedSpine.follow G O S w v k C t T c j a b X Z H TY NO ST NC small rc)).
Qed.
Theorem observed G O K J k C n D cap L e t T c j a b X Z (M:derives G (rel O K J k C n D cap L e))
 (TY:derives G (typing O k C t T)) (NO:derives G (nf O k t)) (ST:derives G (typing O k C T (sort c))) (NC:derives G (grd O c j))
 (RT:derives G (replaced J Zero n e t (lam a b))) (TP:derives G (typing J n D (lam a b)(pi X Z))):
 derives G (R.origin O J k C n D t T j X Z).
Proof.
 eapply (ArithmeticFusedReturnedFrameChoice.choose G O K J k C n D cap L e);[exact M|].
 intros K' f mv S w root H obs0;rewrite origin_ren.
 pose proof (mv _ TY) as ty;rewrite typing_rename in ty. pose proof (mv _ NO) as no;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in no.
 pose proof (mv _ ST) as st;rewrite typing_rename,ArithmeticArgumentPruning.unary_rename in st.
 pose proof (mv _ NC) as nc;unfold grd in nc;rewrite ArithmeticCheckerFacts.fact_rename in nc.
 pose proof (mv _ RT) as rt;rewrite replaced_rename,ArithmeticBinaryConstructors.binary_rename in rt.
 pose proof (mv _ TP) as tp;rewrite typing_rename,!ArithmeticBinaryConstructors.binary_rename in tp.
 exact (at_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H obs0 ty no st nc rt tp).
Qed.
Theorem application G O K J k C n D cap L I arg t T c j A a b X Z (M:derives G (rel O K J k C n D cap L (ext I arg)))
 (TY:derives G (typing O k C t T)) (NO:derives G (nf O k t)) (ST:derives G (typing O k C T (sort c))) (NC:derives G (grd O c j))
 (ID:derives G (ArithmeticHereditaryFacts.fact (worker_table J)(Succ(worker_bound J)) Identity [n;I]))
 (R0:derives G (ArithmeticHereditaryFacts.fact (worker_table J)(Succ(worker_bound J)) Apply [Succ Zero;n;lam A t;arg;lam a b]))
 (TP:derives G (typing J n D (lam a b)(pi X Z))):derives G (R.origin O J k C n D t T j X Z).
Proof.
 assert (MJ:derives G (conditions J)) by (get M).
 pose proof (A.application _ _ _ _ _ _ _ _ MJ R0) as sf.
 exact (observed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M TY NO ST NC
 (ArithmeticTypedSourceSubstitutionExposure.replace G (syntax_bound J)(worker_bound J)(syntax_table J)(worker_table J) Zero n I arg t (lam a b)
 (original_model _ _ MJ)(worker_model _ _ MJ) ID sf) TP).
Qed.
End ArithmeticFusedObservedReturn.
Print Assumptions ArithmeticFusedObservedReturn.observed.
Print Assumptions ArithmeticFusedObservedReturn.application.
