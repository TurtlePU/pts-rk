(** Standard-readback packages for the two children required by application.
    The operand uses the original shared graph. The codomain uses the funded
    product projection at the successor depth. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticConstructedStandardReadbackSyntax ArithmeticTermTowerBounds
 ArithmeticNeutralSquarePrice ArithmeticNeutralTraceReadback ArithmeticNeutralProjectionBudget ArithmeticNeutralCommonSubstitutions ArithmeticGreedyBoundedEndpoint ArithmeticGreedyResidualEndpoint ArithmeticGreedyLocalPrice
 ArithmeticTypedSourceParallelContractum ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticNormalizedFacts ArithmeticSelectedSourceHistories ArithmeticSourceModelWitnesses
 ArithmeticTypedSourceSuperReplayHeight ArithmeticProjectedRawInput ArithmeticLambdaWorkerProfile ArithmeticNormalHistorySyntax ArithmeticProductResidualHistories ArithmeticGreedyProductProjection
 ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticGreedyReadbackPrice.
Module ArithmeticNeutralReadbackChildren.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation it:=iterate.
Local Abbreviation src:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation pay:=ArithmeticNeutralSquarePrice.paid.
Local Abbreviation pkg:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Abbreviation row:=ArithmeticNeutralCommonSubstitutions.row.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation bill:=ArithmeticGreedyBoundedEndpoint.price.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation win:=ArithmeticNeutralProjectionBudget.window.
Local Abbreviation br:=ArithmeticProductResidualHistories.branches.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation tcost:=ArithmeticNeutralTraceReadback.budget.
Local Opaque iterate.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Lemma pay_ren b v f:rename_formula f (pay b v)=pay (rn f b)(rn f v).
Proof. unfold pay;cbn [rename_formula];rewrite ArithmeticConstructedStandardReadbackSyntax.syntax_bound_rename,ArithmeticConstructedStandardReadbackSyntax.normal_bound_rename;reflexivity. Qed.
Theorem argument G P Q v q n A a x r out L X (M:derives G (conditions P))(N:derives G (conditions Q))(R:derives G (ready v q))
 (T:derives G (nf P (Succ n) a))(A0:derives G (nf P n x))(O:derives G (nf Q n out))(H:derives G (seen v q n A a x r out L))
 (PS:derives G (Le (syntax_bound P) v))(PN:derives G (Le (normal_bound P) v))(NN:derives G (Le n v))
 (go:forall J g y b,ext G J g->row J (rn g v) Substitute [Zero;rn g x;rn g a;y]->derives J (pkg b (rn g n) y (rn g out))->derives J (pay b (it 1100 (rn g v)))->derives J (rename_formula g X)):derives G X.
Proof.
 pose (p:=src v q);pose (b:=bill P p n out r);pose proof (and_right _ _ _ H) as next.
 pose proof (ArithmeticGreedyBoundedEndpoint.read G P p Q n a x out r L M (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ R) N T A0 O next) as h.
 pose proof (ArithmeticGreedyLocalPrice.total G v q P n out r PS PN NN (ArithmeticGreedyBoundedEndpoint.from_next _ _ _ _ _ _ _ _ next)) as paid.
 eapply ex_elim;[exact h|];match goal with |-derives (?U::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G U);pose proof (and_right _ _ _ (here K U)) as at0 end.
 eapply (go _ S (Var 0)(rn S b) m);[|eapply and_right;exact at0|].
 - exists (rn S (p 2)),(rn S (p 1));split;[split|].
   + pose proof (m _ (and_left _ _ _ (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ R))) as mo;rewrite model_rename in mo;exact mo.
   + assert (bw:derives G (Le (p 2)(it 256 v))) by (eapply transitive;[apply ArithmeticTypedSourceSuperReplayHeight.syntax|apply height_monotone;lia]);pose proof (m _ bw) as z;cbn [rename_formula] in z;rewrite iterate_rename in z;exact z.
   + eapply and_left;exact at0.
 - change (derives G (pay b (it 1100 v))) in paid;pose proof (m _ paid) as pr;rewrite pay_ren,iterate_rename in pr;exact pr.
Qed.
Theorem codomain G Q v W R q n x A B prod r lift d e a b h l (N:derives G (conditions Q))(F:derives G (nf Q (Succ n) b))(S:sc G (Succ n) e)
 (M:derives G (frm q))(win0:derives G (win q v d e r))(rows:derives G (br W R q n Zero x A B prod r lift d e a b h l))
 (nw:derives G (Le (Succ n)(it 256 v)))(ww:derives G (Le W (it 256 v)))(up:derives G (Le prod (it 48 v))):
 derives G (let k:=tcost q (Succ n) b r v in And (pkg k (Succ n) e b)(pay k (it 1100 v))).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ rows)) as raw0;pose proof (and_right _ _ _ raw0) as proj.
 assert (e0:derives G (Le e (it 256 v))) by (eapply transitive;[|exact ww];apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Substitute [Succ Zero;lift;B;e] 3 (and_left _ _ _ raw0))).
 assert (b0:derives G (Le b (it 301 v))).
 { pose proof (and_left _ _ _ proj) as pe;eapply transitive;[eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|eapply left_equality;[exact pe|exact up]]|apply height_monotone;lia]. }
 apply and_intro.
 - eapply (ArithmeticNeutralTraceReadback.read G q v (Succ n) e b r Q);[exact M|exact N|exact F|exact S|exact nw|exact e0|eapply and_left;eapply and_right;exact win0|eapply ArithmeticLambdaWorkerProfile.prefix_value;do 2 eapply and_right;exact proj].
 - eapply ArithmeticNeutralTraceReadback.price;[eapply transitive;[exact nw|apply height_monotone;lia]|exact b0|do 2 eapply and_right;exact win0].
Qed.
End ArithmeticNeutralReadbackChildren.
Print Assumptions ArithmeticNeutralReadbackChildren.argument.
Print Assumptions ArithmeticNeutralReadbackChildren.codomain.
