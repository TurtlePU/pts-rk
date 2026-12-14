(** Initialize a hidden classifier at the very occurrence where the
    captured worker needs it. All launch data come from the two source
    premises, the actual retained path, and its original declaration. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTypedSourceTransfer ArithmeticAuxiliaryTypingConstructors ArithmeticCallBounds ArithmeticWorkerBodyLabelledLambda
 ArithmeticTypingOffsetParameters ArithmeticSelectedStampLeaves ArithmeticSelectedStampWitness ArithmeticSelectedDeclarationHead ArithmeticSelectedDeclarations ArithmeticSelectedStampSupply
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetLambdaPath ArithmeticFusedSymbolicTargetWindow
 ArithmeticFusedSymbolicVariableDepth ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedPathDeclarationSortRanks ArithmeticDevelopedClassifierNormal ArithmeticDevelopedRetainedGrades
 ArithmeticDevelopedPaidClassifier ArithmeticCapturedBetaEndpoint ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticParallelPassObservation ArithmeticDomainSyntax.
Module ArithmeticDevelopedCapturedLive.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Module H:=ArithmeticFusedPathDeclarationHead.ArithmeticFusedPathDeclarationHead.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rn:=rename_term. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation srt:=(unary TSort). Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation frm:=ArithmeticSelectedDeclarationHead.inputs. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation offer:=ArithmeticDevelopedPaidClassifier.offer. Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Ltac lift m H law:=let v:=fresh in pose proof(m _ H)as v;rewrite law in v;exact v.
Local Ltac field H:=first[exact H|exact(and_left _ _ _ H)|let v:=constr:(and_right _ _ _ H)in field v].
Record seed G X S n k C D T c u V b i d w q:=Seed{
 marks:derives G(ready X); declaration:derives G(frm S(prefixes X)(obs X));
 classifier_normal:derives G(nf(obs X)(Succ n)T); classifier_type:derives G(ty(obs X)(Succ n)C T(srt c));
 tracked:derives G(ArithmeticSelectedDeclarations.tracks(prefixes X)(Succ n)C k i);
 operand_normal:derives G(nf(obs X)n u);operand_type:derives G(ty(obs X)n D u V);
 operand_grade:derives G(ArithmeticWorkerBodyLabelledLambda.sorted(obs X)n D V b i);
 cutoff:derives G(Le k n);funded:derives G(Le i d); depth_bound:derives G(Le n w);operand_bound:derives G(Le u w);classifier_bound:derives G(Le T w);
 recorded:derives G(frame q)
}.
Definition seed_at G Q F T A budget v r p q root s D C V T0 c d w control S H1 R W B (X:=Settings(dst F T A)H1 R W B)
 (b:H.basis G Q F T A budget v r p q root s D C)(rn0:derives G(Eq(r 0)(root 0)))(M:derives G(ready X))(fr:derives G(frm S H1(dst F T A)))
 (point:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V))(N:derives G(nf(dst F T A)(Succ(s 0))T0))(source:derives G(ty(dst F T A)(Succ(s 0))(s 1)T0(srt c)))(size:derives G(ArithmeticFusedPathDeclarationSquarePrice.bounds Q w))(smallT:derives G(Le T0 w))
 (credit:derives G(Le(r 8)d))(pass:derives G(frame control)):
 seed G X S(s 0)(s 2)(s 1)D T0 c(s 3)V(r 7)(r 8)d w control.
Proof.
 pose(phys:=H.physical b). pose(st:=and_left _ _ _ phys). pose(path:=and_left _ _ _ (and_right _ _ _ phys)).
 pose(site:=ArithmeticFusedSymbolicOffsetLambdaPath.travel G Q F T A budget r p q root (r 1) s D (H.ready b)(H.frame b)(H.start b)path).
 pose(age:=and_left _ _ _ site). pose(inside:=H.inside b). pose(box:=ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ st).
 pose(val:=ArithmeticDevelopedRetainedGrades.at_operand G Q F T A budget r(s 0)(s 2)(s 1)D(s 3)V (H.ready b)age(and_left _ _ _ (and_right _ _ _ site))(and_left _ _ _ box)(and_left _ _ _ (and_right _ _ _ box))point).
 pose(track:=ArithmeticDevelopedRetainedGrades.at_path G Q F T A budget r H1 S p q root s D (H.ready b)inside
 (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M)))fr rn0 (H.ctx b)(H.cut0 b)path).
 pose(rr:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ st)))))).
 pose(uu:=ArithmeticAuxiliaryTypingConstructors.external_field G _ _ w Substitute[s 2;s 3;s 4;s 6]1(and_left _ _ _ size)rr).
 exact(Seed G X S(s 0)(s 2)(s 1)D T0 c(s 3)V(r 7)(r 8)d w control M fr N
 source track
 (and_right _ _ _ (and_left _ _ _ val))(and_left _ _ _ (and_left _ _ _ val))(and_right _ _ _ val)(ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ age)credit
 (transitive _ _ _ _ (and_left _ _ _ box)(and_right _ _ _ size))uu smallT pass).
Qed.
Definition at_point G Q F T A budget v r p q root s D C V T0 c d w control S H1 R W B Result (X:=Settings(dst F T A)H1 R W B)
 (b:H.basis G Q F T A budget v r p q root s D C)(rn0:derives G(Eq(r 0)(root 0)))(M:derives G(ready X))(fr:derives G(frm S H1(dst F T A)))
 (point:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V))(N:derives G(nf(dst F T A)(Succ(s 0))T0))(source:derives G(ty(dst F T A)(Succ(s 0))(s 1)T0(srt c)))(size:derives G(ArithmeticFusedPathDeclarationSquarePrice.bounds Q w))(smallT:derives G(Le T0 w))
 (credit:derives G(Le(r 8)d))(pass:derives G(frame control))(go:offer G control w(s 0)(s 2)(s 3)T0 d Result):derives G Result.
Proof.
 destruct(seed_at G Q F T A budget v r p q root s D C V T0 c d w control S H1 R W B b rn0 M fr point N source size smallT credit pass).
 eapply(ArithmeticDevelopedPaidClassifier.at_track G X S(s 0)(s 2)(s 1)D T0 c(s 3)V(r 7)(r 8)d w control Result);assumption.
Qed.
Theorem observe G Q F T A budget v r p q root s D C t T0 c d w control Z (b:H.basis G Q F T A budget v r p q root s D C)(root_n:derives G(Eq(r 0)(root 0)))
 (size:derives G(ArithmeticFusedPathDeclarationSquarePrice.bounds Q w))(classified:derives G(ty Q(Succ(s 0))(s 1)t T0))(formation:derives G(ty(dst F T A)(Succ(s 0))(s 1)T0(srt c)))(credit:derives G(Le(r 8)d))(pass:derives G(frame control))
 (go:forall J f X S V,mv G J f->seed J X S(rn f(s 0))(rn f(s 2))(rn f(s 1))(rn f D)(rn f T0)(rn f c)(rn f(s 3))V(rn f(r 7))(rn f(r 8))(rn f d)(rn f w)(ren f control)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(phys:=H.physical b). pose(path:=and_left _ _ _ (and_right _ _ _ phys)).
 pose(site:=ArithmeticFusedSymbolicOffsetLambdaPath.travel G Q F T A budget r p q root (r 1) s D (H.ready b)(H.frame b)(H.start b)path).
 pose(wf:=ArithmeticFusedPathDeclarationSortRanks.wf_here _ _ _ _ _ _ _ _ _ _ _ _ _ _ b).
 pose(mz:=and_left _ _ _ (and_right _ _ _ (H.ready b))).
 pose(tb:=ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Typing[Succ(s 0);s 1;t;T0]3 classified).
 pose(ts:=transitive _ _ _ _ tb(and_right _ _ _ size)).
 pose(regular:=ArithmeticDevelopedClassifierNormal.fixed G Q(dst F T A)v(Succ(s 0))(s 1)t T0 (and_left _ _ _ (H.ready b))mz(H.small b)(H.funds b)classified).
 eapply(ArithmeticFusedSymbolicOffsetEvidence.open0 G Q F r(s 0)(s 2)(s 1)D(s 3)Z(imp_elim _ _ _ (and_right _ _ _ (and_right _ _ _ site))wf)).
 intros J f V m pt0. eapply(ArithmeticSelectedStampSupply.supply J(rename_parameters f(dst F T A)) _ ltac:(lift m mz conditions_rename)).
 intros L g S H1 R W B more P M fr _ _. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(mg:=join _ _ _ _ _ m more). pose(fg:=fun j=>g(f j)).
 pose(bb:=H.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mg b).
 pose proof(more _ pt0)as point;rewrite ArithmeticFusedSymbolicOffsetEvidence.point_ren in point.
 pose proof(mg _ formation)as orig;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in orig.
 assert(pp:P=dst(O.rename_parameters fg F)(rn fg T)(rn fg A)).
 {unfold P;rewrite ArithmeticCapturedBetaEndpoint.model_comp;reflexivity. }
 rewrite pp in M,fr.
 eapply(go L fg (Settings(dst(O.rename_parameters fg F)(rn fg T)(rn fg A))H1 R W B) S (rn g V) mg).
 eapply(seed_at L(rename_parameters fg Q)(O.rename_parameters fg F)(rn fg T)(rn fg A)(rn fg budget)(rn fg v)(ren fg r)(ren fg p)(ren fg q)(ren fg root)(ren fg s)(rn fg D)(rn fg C)(rn g V)
 (rn fg T0)(rn fg c)(rn fg d)(rn fg w)(ren fg control)S H1 R W B bb (mg _ root_n) M fr);[|lift mg regular ArithmeticHereditaryNormalSyntax.normal_rename|exact orig|lift mg size ArithmeticFusedPathDeclarationSquarePrice.bounds_ren|exact(mg _ ts)|exact(mg _ credit)|lift mg pass ArithmeticParallelPassObservation.frame_rename].
 assert(renF:O.rename_parameters g(O.rename_parameters f F)=O.rename_parameters fg F).
 {unfold O.rename_parameters;rewrite O.map_parameters_compose;apply O.map_parameters_ext;intro x;exact(rename_term_comp x g f). }
 rewrite renF,ArithmeticCapturedBetaEndpoint.model_comp in point;repeat rewrite rename_term_comp in point.
 unfold ArithmeticFusedSymbolicOffsetEvidence.point in point|-*;unfold ArithmeticParallelPassObservation.ren in point;cbn beta in point;repeat rewrite rename_term_comp in point;exact point.
Qed.
Theorem at_budget G Q F T A budget v r p q root s D C t T0 c d w control Z (b:H.basis G Q F T A budget v r p q root s D C)(root_n:derives G(Eq(r 0)(root 0)))
 (size:derives G(ArithmeticFusedPathDeclarationSquarePrice.bounds Q w))(classified:derives G(ty Q(Succ(s 0))(s 1)t T0))(formation:derives G(ty(dst F T A)(Succ(s 0))(s 1)T0(srt c)))(credit:derives G(Le(r 8)d))(pass:derives G(frame control))
 (go:offer G control w(s 0)(s 2)(s 3)T0 d Z):derives G Z.
Proof.
 eapply(observe G Q F T A budget v r p q root s D C t T0 c d w control Z b root_n size classified formation credit pass).
 intros J f X S V m seed0;destruct seed0.
 eapply(ArithmeticDevelopedPaidClassifier.at_track J X S(rn f(s 0))(rn f(s 2))(rn f(s 1))(rn f D)(rn f T0)(rn f c)(rn f(s 3))V(rn f(r 7))(rn f(r 8))(rn f d)(rn f w)(ren f control));try eassumption.
 exact(ArithmeticDevelopedPaidClassifier.carry _ _ _ _ _ _ _ _ _ _ _ m go).
Qed.
Theorem on_path_observed G Q F T A budget v r p q root s D C t T0 c d control Z (b:H.basis G Q F T A budget v r p q root s D C)(root_n:derives G(Eq(r 0)(root 0)))
 (classified:derives G(ty Q(Succ(s 0))(s 1)t T0))(formation:derives G(ty(dst F T A)(Succ(s 0))(s 1)T0(srt c)))(credit:derives G(Le(r 8)d))(pass:derives G(frame control))
 (go:offer G control v(s 0)(s 2)(s 3)T0 d Z):derives G Z.
Proof.
 exact(at_budget G Q F T A budget v r p q root s D C t T0 c d v control Z b root_n (H.small b) classified formation credit pass go).
Qed.
Theorem on_path G Q F T A budget v r p q root s D C t T0 c d control Z (b:H.basis G Q F T A budget v r p q root s D C)(root_n:derives G(Eq(r 0)(root 0)))
 (classified:derives G(ty Q(Succ(s 0))(s 1)t T0))(formation:derives G(ty Q(Succ(s 0))(s 1)T0(srt c)))(credit:derives G(Le(r 8)d))(pass:derives G(frame control))
 (go:offer G control v(s 0)(s 2)(s 3)T0 d Z):derives G Z.
Proof.
 eapply(on_path_observed G Q F T A budget v r p q root s D C t T0 c d control Z b root_n classified);[|exact credit|exact pass|exact go].
 eapply ArithmeticTypedSourceTransfer.auxiliary;[exact(H.inside b)|exact formation].
Qed.
End ArithmeticDevelopedCapturedLive.
Print Assumptions ArithmeticDevelopedCapturedLive.on_path.
