(** A genuine contraction fixes the raw body, argument, and result before
    their remaining sweeps. Reading their three normal endpoints gives an
    actual substitution of the final body, with a readback to the whole
    endpoint in the stipulated destination. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticNeutralTraceReadback ArithmeticNeutralProjectionBudget ArithmeticCapturedLambdaProjection ArithmeticCapturedSquarePrice ArithmeticNeutralSquarePackages ArithmeticNeutralSquarePrice
 ArithmeticNeutralClassifierReadback ArithmeticSourceModelWitnesses ArithmeticGreedyBoundedEndpoint ArithmeticGreedyLocalPrice ArithmeticGreedyProductProjection ArithmeticTypedSourceParallelContractum
 ArithmeticParallelPassObservation ArithmeticParallelPassBounds ArithmeticLambdaWorkerProfile ArithmeticFusedZeroHead ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticNormalCallBounds
 ArithmeticConstructedStandardReadbackSyntax ArithmeticTypedSourceSuperReplayHeight ArithmeticTypedSourceGreedyReplay ArithmeticCallBounds ArithmeticDiscreteOrder ArithmeticProjectedRawInput
 ArithmeticTypedLambdaBody ArithmeticFusedCompactVariableOrigin ArithmeticTypedEnvironmentSyntax ArithmeticSuccessorDeductions ArithmeticExponentLaws ArithmeticParallelPassViewSyntax.
Module ArithmeticCapturedContractumReadback.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation it:=iterate.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation shr:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix.
Local Abbreviation win:=ArithmeticNeutralProjectionBudget.window.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation pay:=ArithmeticNeutralSquarePrice.paid.
Local Abbreviation pkg:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Abbreviation cost:=ArithmeticNeutralTraceReadback.budget.
Local Abbreviation same:=ArithmeticGreedyProductProjection.Binder.fields.
Local Abbreviation runs:=ArithmeticParallelPassBounds.runs.
Local Abbreviation raw:=ArithmeticParallelPassBounds.raw.
Local Abbreviation reg:=ArithmeticParallelPassBounds.region.
Local Abbreviation contracted:=ArithmeticParallelPassViewSyntax.contracted.
Local Abbreviation res Q n a b z:=(ArithmeticNeutralClassifierReadback.receipt (syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q) n a b z).
Local Opaque iterate.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac grow H:=eapply transitive;[exact H|apply height_monotone;lia].
Definition raw_in_graph G v:derives G (Le (raw v)(runs v)).
Proof. eapply transitive;[apply ArithmeticParallelPassBounds.raw_region|exact (ArithmeticCallBounds.call_field G Context [reg v;reg v;reg v] 0)]. Defined.
Definition simple G Q v p n t z r (M:derives G (frm (shr v p)))(N:derives G (conditions Q))(T:sc G n t)
 (Z:derives G (nf Q n z))(NN:derives G (Le n (it 256 v)))(B:derives G (Le t (raw v)))(H:derives G (pre ((shr v p) 0)((shr v p) 5) n t z r)):
 derives G (let k:=cost (shr v p) n z r v in And (pkg k n t z)(pay k (it 1100 v))).
Proof.
 pose proof (ArithmeticGreedyBoundedEndpoint.from_prefix _ _ _ _ _ _ _ H) as en;apply and_intro.
 - eapply ArithmeticNeutralTraceReadback.read;[exact M|exact N|exact Z|exact T|exact NN|eapply transitive;[exact B|grow (ArithmeticTypedSourceSuperReplayHeight.syntax G v)]|eapply transitive;[exact B|apply raw_in_graph]|exact H].
 - eapply ArithmeticNeutralTraceReadback.price;[grow NN|apply ArithmeticGreedyLocalPrice.endpoint;eapply and_left;exact en|].
   repeat apply and_intro;first [grow (ArithmeticTypedSourceSuperReplayHeight.graph G v)|grow (ArithmeticTypedSourceSuperReplayHeight.syntax G v)|grow (ArithmeticTypedSourceGreedyReplay.forms_price G v)|eapply transitive;[eapply and_right;exact en|grow (ArithmeticTypedSourceSuperReplayHeight.graph G v)]].
Qed.
Definition slots Q v p n b b' a a' z u bK aK uK i:=nth i [bK;aK;uK;raw v;(shr v p) 1;syntax_bound Q;syntax_table Q;normal_bound Q;normal_table Q;n;b;b';a;a';z;u] Zero.
Definition square G Q v p q src n oldAnn b a z F a' u r ann body L K
 (M:derives G (conditions Q))(PM:derives G (frm (shr v p)))(QM:derives G (frm (shr v q)))(FM:derives G (frm src))
 (W:derives G (win src v oldAnn b r))(shape:derives G (same TLam (src 0)(src 5) n oldAnn b F r ann body L K))
 (sub0:derives G (contracted (shr v p) b a z))(A:derives G (pre ((shr v q) 0)((shr v q) 5) n a a' r))(U:derives G (pre ((shr v p) 0)((shr v p) 5) n z u r))
 (SB:sc G (Succ n) b)(SA:sc G n a)(SZ:sc G n z)(NF:derives G (nf Q n F))(NA:derives G (nf Q n a'))(NU:derives G (nf Q n u))
 (N:derives G (Le n v))(fsize:derives G (Le F (it 301 v)))(S0:derives G (Le (it 3363 v)(syntax_bound Q)))(N0:derives G (Le (it 3363 v)(normal_bound Q))):derives G (res Q n a' body u).
Proof.
 pose proof (and_left _ _ _ shape) as E;assert (f0:derives G (nf Q n (lam ann body))) by (eapply ArithmeticFactTransport.transport;[|exact NF];repeat first [split|apply eq_reflexivity|exact tt|exact E]).
 pose proof (ArithmeticFusedZeroHead.second _ Q ArithmeticBinaryConstructors.LamNode n ann body M f0) as nb.
 assert (bn:derives G (Le body (it 301 v))) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|eapply left_equality;[exact E|exact fsize]]).
 assert (se:derives G (Le (Succ n)(it 256 v))) by (eapply transitive;[eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact N|apply ArithmeticExponentLaws.lower]|apply (height_monotone 1 256);lia]).
 assert (nn:derives G (Le n (it 256 v))) by (eapply transitive;[exact N|apply increasing]).
 pose (t:=cost src (Succ n) body r v).
 assert (cb:derives G (And (pkg t (Succ n) b body)(pay t (it 1100 v)))).
 { apply and_intro;[eapply ArithmeticNeutralTraceReadback.read;[exact FM|exact M|exact nb|exact SB|exact se| |get W|eapply ArithmeticLambdaWorkerProfile.prefix_value;do 2 eapply and_right;exact shape]|eapply ArithmeticNeutralTraceReadback.price;[grow se|exact bn|do 2 eapply and_right;exact W]].
   eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Substitute [Zero;a;b;z] 2 sub0)|grow (ArithmeticTypedSourceSuperReplayHeight.syntax G v)]. }
 pose proof (simple G Q v q n a a' r QM M SA NA nn ltac:(apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Substitute [Zero;a;b;z] 1 sub0)) A) as ac.
 pose proof (simple G Q v p n z u r PM M SZ NU nn ltac:(apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Substitute [Zero;a;b;z] 3 sub0)) U) as uc.
 pose (data:=slots Q v p n b body a a' z u t (cost (shr v q) n a' r v)(cost (shr v p) n u r v)).
 pose proof (ArithmeticCapturedSquarePrice.bound G data v ltac:(grow (ArithmeticTypedSourceSuperReplayHeight.syntax G v)) (and_right _ _ _ cb)(and_right _ _ _ ac)(and_right _ _ _ uc)) as sz.
 eapply (ArithmeticNeutralSquarePackages.square G data);[|eapply and_left;exact cb|eapply and_left;exact ac|eapply and_left;exact uc].
 apply and_intro;[eapply and_left;exact PM|apply and_intro;[exact sub0|apply and_intro;[exact (original_model _ _ M)|apply and_intro;[exact (normal_model _ _ M)|apply and_intro;[eapply transitive;[exact sz|exact S0]|eapply transitive;[exact sz|exact N0]]]]]].
Qed.
Definition body_typed G Q n D F A B ann body (M:derives G (conditions Q))(N:derives G (nf Q n F))(T:derives G (ty Q n D F (pi A B)))(E:derives G (Eq F (lam ann body))):
 derives G (And (Eq ann A)(typed Q (Succ n)(xt D A) body B)).
Proof.
 assert (f0:derives G (nf Q n (lam ann body))) by (eapply ArithmeticFactTransport.transport;[|exact N];repeat first [split|apply eq_reflexivity|exact tt|exact E]).
 assert (t0:derives G (ty Q n D (lam ann body)(pi A B))) by (eapply ArithmeticFactTransport.transport;[|exact T];repeat first [split|apply eq_reflexivity|exact tt|exact E]).
 pose proof (ArithmeticTypedLambdaBody.body _ _ _ _ _ n D ann body A B (normal_model _ _ M)(ArithmeticFusedZeroHead.first _ Q ArithmeticBinaryConstructors.LamNode n ann body M f0) t0) as inp.
 apply and_intro;[eapply and_left;exact inp|apply and_intro;[eapply and_right;exact inp|exact (ArithmeticFusedZeroHead.second _ Q ArithmeticBinaryConstructors.LamNode n ann body M f0)]].
Qed.
End ArithmeticCapturedContractumReadback.
Print Assumptions ArithmeticCapturedContractumReadback.square.
Print Assumptions ArithmeticCapturedContractumReadback.body_typed.
