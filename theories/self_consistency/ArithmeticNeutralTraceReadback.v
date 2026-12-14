(** A projected raw child history, its scope and its normal endpoint determine
    a standard readback in a uniformly bounded pair of checker tables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticProjectedRawInput ArithmeticSourceModelWitnesses ArithmeticGreedyBoundedEndpoint ArithmeticGreedyReadbackPrice ArithmeticGreedyResidualReadback
 ArithmeticGreedyLocalPrice ArithmeticGreedySweepHistorySyntax ArithmeticGreedyWalkWitness ArithmeticGreedySeparateReadback ArithmeticFusedZeroBinderPrice
 ArithmeticParallelPassObservation ArithmeticLambdaWorkerProfile ArithmeticNeutralSquarePrice ArithmeticTypedModelSyntax ArithmeticConstructedStandardReadbackSyntax
 ArithmeticNormalHistorySyntax ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSubstitutionModelRecovery.
Module ArithmeticNeutralTraceReadback.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term.
Local Abbreviation sub:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation bud:=ArithmeticGreedyResidualReadback.budget.
Local Abbreviation package:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Abbreviation tiny:=ArithmeticGreedyBoundedEndpoint.seed.
Local Abbreviation inst:=ArithmeticTypedModelSyntax.instance.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix.
Local Abbreviation paid:=ArithmeticNeutralSquarePrice.paid.
Local Abbreviation low:=ArithmeticSubstitutionModelRecovery.syntax_limit.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation nrm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation sx:=ArithmeticConstructedStandardReadbackSyntax.syntax_bound.
Local Abbreviation nx:=ArithmeticConstructedStandardReadbackSyntax.normal_bound.
Local Opaque iterate.
Lemma budget_sub q I J N n r f:subst_term f (bud q I J N n r)=bud (sub f q)(subst_term f I)(subst_term f J)(subst_term f N)(subst_term f n)(subst_term f r).
Proof. unfold bud;rewrite ArithmeticGreedyReadbackPrice.cap_sub;unfold ArithmeticGreedySweepHistorySyntax.carrier;cbn [subst_term];rewrite ArithmeticGreedyWalkWitness.width_subst;reflexivity. Qed.
Definition keys:=(ArithmeticGreedyReadbackPrice.slots (Var 0)(Var 1)(Var 2)).
Definition template:=bud keys (Var 3)(Var 4)(Var 5)(Var 6)(Var 7).
Lemma hgt: height template<=308. Proof. vm_compute;lia. Qed.
Definition common G q I J N n r B (H:forall i,derives G (Le (nth i [q 0;q 2;q 4;I;J;N;n;r] Zero) B)):derives G (Le (bud q I J N n r)(iterate 308 B)).
Proof. pose proof (expression_bound template G _ B H) as z;unfold template in z;rewrite budget_sub in z;eapply transitive;[exact z|apply height_monotone;exact hgt]. Qed.
Definition budget q n u r v:=let P:=inst (tiny n u) Zero Zero Zero Zero in bud q (iterate 409 v)(syntax_bound P)(normal_bound P) n r.
Lemma budget_ren q n u r v f:rn f (budget q n u r v)=budget (ren f q)(rn f n)(rn f u)(rn f r)(rn f v).
Proof. unfold budget;rewrite ArithmeticGreedyResidualReadback.budget_ren,iterate_rename;cbn [inst syntax_bound normal_bound];rewrite ArithmeticTypedModelSyntax.syntax_limit_rename,ArithmeticTypedModelSyntax.normal_limit_rename,ArithmeticGreedyBoundedEndpoint.seed_ren;reflexivity. Qed.
Definition fields q r v:=And (Le (q 0)(iterate 650 v))(And (Le (q 2)(iterate 650 v))(And (Le (q 4)(iterate 650 v))(Le r (iterate 650 v)))).
Local Ltac grow h:=eapply transitive;[exact h|apply height_monotone;lia].
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Theorem price G q n u r v (N:derives G (Le n (iterate 301 v)))(U:derives G (Le u (iterate 301 v)))(F:derives G (fields q r v)):derives G (paid (budget q n u r v)(iterate 1100 v)).
Proof.
 assert (b:derives G (Le (tiny n u)(iterate 386 v))) by (rewrite (iterate_add 85 301);apply (ArithmeticFusedZeroBinderPrice.two _ _ ArithmeticGreedyLocalPrice.seed_sub ArithmeticGreedyLocalPrice.seed_height);assumption).
 pose proof (ArithmeticSourceModelWitnesses.carriers _ _ _ b) as cc;rewrite <-(iterate_add 256 386) in cc.
 assert (s:derives G (Le (budget q n u r v)(iterate 958 v))).
 { rewrite (iterate_add 308 650);apply common;intros [|[|[|[|[|[|[|[|i]]]]]]]];cbn [nth];first [get F|apply height_monotone;lia|grow (and_left _ _ _ cc)|grow (and_right _ _ _ cc)|grow N|destruct i;apply zero]. }
 apply and_intro.
 - eapply transitive with (t:=iterate (58+958) v);[rewrite iterate_add;apply (ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticConstructedStandardReadbackSyntax.syntax_bound_subst ArithmeticGreedyLocalPrice.syntax_height);exact s|apply height_monotone;lia].
 - eapply transitive with (t:=iterate (132+958) v);[rewrite iterate_add;apply (ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticConstructedStandardReadbackSyntax.normal_bound_subst ArithmeticGreedyLocalPrice.normal_height);exact s|apply height_monotone;lia].
Qed.
Local Ltac take m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Definition at_scope G q v n t u r Z R (M:derives G (frame q))(N:derives G (conditions Z))(F:derives G (nrm Z n u))
 (O:derives G (model (iterate 409 v) R (Succ(iterate 409 v))))(S:derives G (fact R (Succ(iterate 409 v)) Scope [n;t]))
 (T:derives G (Le t (q 0)))(P:derives G (pre (q 0)(q 5) n t u r)):derives G (package (budget q n u r v) n t u).
Proof.
 eapply (ArithmeticSourceModelWitnesses.with_model G (tiny n u));intros J f A B C D mv _ _ _ _ mm;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename,budget_ren.
 rewrite ArithmeticGreedyBoundedEndpoint.seed_ren in mm;pose (Z0:=inst (tiny (rn f n)(rn f u)) A B C D).
 eapply (ArithmeticGreedyResidualReadback.from_prefix J (ren f q) (iterate 409 (rn f v))(rn f R)(syntax_bound Z0) A (normal_bound Z0) B);
 [take mv M ArithmeticParallelPassObservation.frame_rename| |exact (original_model _ _ mm)|exact (normal_model _ _ mm)|exact (mv _ T)| |take mv P ArithmeticLambdaWorkerProfile.prefix_rename|].
 - pose proof (mv _ O) as o;rewrite model_rename in o;cbn [rename_term] in o;rewrite iterate_rename in o;exact o.
 - pose proof (mv _ S) as s;rewrite fact_rename in s;cbn [rename_term map] in s;rewrite iterate_rename in s;exact s.
 - eapply (ArithmeticGreedyBoundedEndpoint.recover _ (rename_parameters f Z));[take mv N conditions_rename|take mv F ArithmeticHereditaryNormalSyntax.normal_rename|exact mm].
Qed.
Theorem read G q v n t u r Z (M:derives G (frame q))(N:derives G (conditions Z))(F:derives G (nrm Z n u))(S:sc G n t)
 (NN:derives G (Le n (iterate 256 v)))(TT:derives G (Le t (iterate 256 v)))(T:derives G (Le t (q 0)))(P:derives G (pre (q 0)(q 5) n t u r)):derives G (package (budget q n u r v) n t u).
Proof.
 eapply (ArithmeticProjectedRawInput.fresh G (iterate 409 v));intros J f R mv mr;rewrite iterate_rename in mr.
 rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename,budget_ren.
 eapply (at_scope J (ren f q)(rn f v)(rn f n)(rn f t)(rn f u)(rn f r)(rename_parameters f Z) R);[take mv M ArithmeticParallelPassObservation.frame_rename|take mv N conditions_rename|take mv F ArithmeticHereditaryNormalSyntax.normal_rename|exact mr| |exact (mv _ T)|take mv P ArithmeticLambdaWorkerProfile.prefix_rename].
 eapply (ArithmeticProjectedRawInput.small J _ R _ _ (iterate 256 (rn f v)));[exact mr|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ mv S)|apply successor_right|apply successor_right|rewrite (iterate_add 153 256);apply ArithmeticProjectedRawInput.low_cost];first [solve [pose proof (mv _ NN) as z;cbn [rename_formula] in z;rewrite iterate_rename in z;exact z]|solve [pose proof (mv _ TT) as z;cbn [rename_formula] in z;rewrite iterate_rename in z;exact z]].
Qed.
End ArithmeticNeutralTraceReadback.
Print Assumptions ArithmeticNeutralTraceReadback.price.
Print Assumptions ArithmeticNeutralTraceReadback.read.
