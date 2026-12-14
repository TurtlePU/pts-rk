(** Transport the original codomain readback through the outer substitution.
    The argument is the already-normal replacement in the original rule. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTermTowerBounds ArithmeticTypedSourcePackets
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticSourceModelWitnesses ArithmeticProjectedRawInput ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax
 ArithmeticReadbackScopeBounds ArithmeticSourceSubstitutionRawReadback ArithmeticSourceSubstitutionReadbackPrice ArithmeticNeutralSquarePrice
 ArithmeticSelectedSourceHistories ArithmeticTypedSourceParallelContractum ArithmeticParallelPassBounds ArithmeticGreedyBoundedEndpoint ArithmeticConstructedStandardReadbackSyntax
 ArithmeticDiscreteOrder ArithmeticFusedZeroBinderPrice ArithmeticNeutralSquareHeights ArithmeticTypedModelSyntax ArithmeticSourceBinderTrip ArithmeticSourceLocations
 ArithmeticTypedSourceParallelFunding ArithmeticTypedSourceReadbackWindow ArithmeticSourceWindowBudget ArithmeticAdditionCancellation ArithmeticSourceBetaLeafCases ArithmeticTypedSourceLocalSweeps ArithmeticSourceBinderLayout ArithmeticSourceStageSelection ArithmeticDomainSyntax.
Module ArithmeticNeutralRawResult.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSourceLocations.ArithmeticSourceLocations ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation it:=iterate.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation scope:=ArithmeticReadbackScopeBounds.limit.
Local Abbreviation shr:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation pkg:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Abbreviation bill:=ArithmeticSourceSubstitutionRawReadback.bound.
Local Abbreviation paid:=ArithmeticNeutralSquarePrice.paid.
Local Abbreviation sub W R x t total:=(fact R (Succ W) Substitute [Zero;x;t;total]).
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Opaque iterate.
Definition start_height G e a b c r d i k mid p wa wc wt wx v q j h u z (O:obs G e a b c r d i k mid p wa wc wt wx v q j h u z):derives G (Le (it 384 (digit mid)) v).
Proof.
 destruct O as [[tr orig bg rr da dc dt dx] gr D frame A B];pose proof (ArithmeticSourceBinderTrip.body_paid tr) as F;pose proof (ArithmeticSourceBinderTrip.last tr) as last.
 pose proof (ArithmeticTypedSourceParallelFunding.beta G 1178 ltac:(lia) e a b c r d i k mid p tr orig bg) as win.
 pose proof (ArithmeticTypedSourceReadbackWindow.room _ _ _ _ _ win) as tw.
 assert (J:derives G (Le (index b)(e 3))) by (eapply and_left;eapply and_left;exact last).
 assert (T:derives G (Le (ArithmeticTypedSourceLocalSweeps.final mid (p 12))(e 3))) by (eapply transitive;[apply (ArithmeticSourceBinderLayout.ordered 1100)|eapply transitive;[exact tw|exact J]]).
 eapply (ArithmeticSourceWindowBudget.repeated 384 G (e 3)(e 4)(e 5)(e 6)(index mid)(ArithmeticTypedSourceLocalSweeps.final mid (p 12)));[exact (ArithmeticSourceBinderTrip.segment tr)|apply ArithmeticAdditionCancellation.extend_right|exact T|eapply and_left;eapply and_right;do 2 eapply and_left;exact F|exact D].
Qed.
Definition room G e a b c r d i k mid p wa wc wt wx v q j h u z (O:obs G e a b c r d i k mid p wa wc wt wx v q j h u z):derives G (Le (it 153 (normal_bound (at_model mid))) v).
Proof.
 pose proof (start_height _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as C.
 destruct O as [[tr orig bg rr da dc dt dx] gr D frame A B];pose proof (ArithmeticSourceBinderTrip.body_paid tr) as F.
 eapply transitive;[|exact C];eapply transitive with (t:=it (153+58)(digit mid));[rewrite iterate_add;apply monotone;apply (ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticTypedModelSyntax.normal_limit_subst ArithmeticNeutralSquareHeights.original_normal);do 2 eapply and_right;exact F|apply height_monotone;lia].
Qed.
Definition input (p:nat->term) W R total i:=nth i [W;R;Zero;Zero;p 0;p 1;p 1;p 2;p 3;total;Zero;p 4;p 5] Zero.
Definition result G P Z v q p W R total (M:derives G (conditions P))(N:derives G (conditions Z))
 (J:derives G (model W R (Succ W))) (S:derives G (sub W R (p 1)(p 2) total))
 (B:derives G (read P (Succ(p 0))(p 2)(p 4)(p 3)))(A:derives G (read P (p 0)(p 1)(p 5)(p 1)))
 (U:derives G (nf Z (p 0)(p 7)))(H:derives G (next (shr v q)(p 0)(p 3)(p 1)(p 8)(p 6)(p 7)))(F:derives G (ready v q))
 (PS:derives G (Le (syntax_bound P) v))(PN:derives G (Le (normal_bound P) v))(BW:derives G (Le W v)):
 derives G (let k:=bill P (input p W R total)(shr v q)(p 7)(p 6) in And (pkg k (p 0) total (p 7))(paid k (it 1100 v))).
Proof.
 pose (a:=input p W R total).
 assert (raw:derives G (ArithmeticSourceSubstitutionRawReadback.raw P a)) by (apply and_intro;[exact M|apply and_intro;[exact J|apply and_intro;[exact S|apply and_intro;assumption]]]).
 apply and_intro.
 - exact (ArithmeticSourceSubstitutionRawReadback.original G P a (shr v q) Z (p 7)(p 6)(p 8) raw (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ F) N U H).
 - exact (ArithmeticSourceSubstitutionReadbackPrice.total G v q P a (p 7)(p 6) PS PN BW raw (ArithmeticGreedyBoundedEndpoint.from_next _ _ _ _ _ _ _ _ H)).
Qed.
Definition read_scoped G P n t h a W R (M:derives G (conditions P))(J:derives G (model W R (Succ W)))(C:derives G (Le (scope (syntax_bound P)(normal_bound P)) W))(A:derives G (read P n t h a)):ArithmeticProjectedRawInput.scoped G n t.
Proof. exists W,R;split;[exact J|eapply (ArithmeticReadbackScopes.scoped G ArithmeticReadbackScopeSyntax.NormalRead false);[exact C|exact (original_model _ _ M)|exact J|exact (normal_model _ _ M)|exact A]]. Defined.
Theorem source G P n x t h dx c X (M:derives G (conditions P))(B:derives G (read P (Succ n) t h c))(A:derives G (read P n x dx x))
 (go:forall J g y,ext G J g->ArithmeticProjectedRawInput.value J (rn g (normal_bound P))(rn g n) Zero (rn g x)(rn g t) y->derives J (rename_formula g X)):derives G X.
Proof.
 eapply (ArithmeticProjectedRawInput.fresh G (scope (syntax_bound P)(normal_bound P)));intros J g R mv mr;rewrite ArithmeticReadbackScopeBounds.limit_rename in mr.
 pose proof (mv _ M) as m;rewrite conditions_rename in m;pose proof (mv _ B) as b;rewrite ArithmeticTypedSourcePackets.read_rename in b;pose proof (mv _ A) as a;rewrite ArithmeticTypedSourcePackets.read_rename in a.
 eapply (ArithmeticProjectedRawInput.observe J (rn g (normal_bound P))(rn g n) Zero (rn g x)(rn g t));[eapply read_scoped;[exact m|exact mr|apply reflexive|exact a]|eapply read_scoped;[exact m|exact mr|apply reflexive|exact b]|apply zero| | | |].
 - exact (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 0 a).
 - exact (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 1 a).
 - exact (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 1 b).
 - intros K f y mk val;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite ArithmeticEquality.rename_term_comp in val;exact (go _ _ y (ArithmeticSourceStageSelection.compose _ _ _ _ _ mv mk) val).
Qed.
End ArithmeticNeutralRawResult.
Print Assumptions ArithmeticNeutralRawResult.room.
Print Assumptions ArithmeticNeutralRawResult.result.
Print Assumptions ArithmeticNeutralRawResult.source.
