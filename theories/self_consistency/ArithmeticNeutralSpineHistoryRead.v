(** Materialize the actual neutral-source operator substitution and ordinary read from its physical sweep history, once the endpoint is normal. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticConstructedStandardReadbackSyntax ArithmeticTermTowerBounds
 ArithmeticNeutralSquarePrice ArithmeticNeutralTraceReadback ArithmeticNeutralProjectionBudget ArithmeticNeutralCommonSubstitutions ArithmeticGreedyBoundedEndpoint ArithmeticGreedyResidualEndpoint ArithmeticGreedyLocalPrice
 ArithmeticTypedSourceParallelContractum ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticNormalizedFacts ArithmeticSelectedSourceHistories ArithmeticSourceModelWitnesses
 ArithmeticTypedSourceSuperReplayHeight ArithmeticProjectedRawInput ArithmeticLambdaWorkerProfile ArithmeticNormalHistorySyntax ArithmeticProductResidualHistories ArithmeticGreedyProductProjection
 ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticGreedyReadbackPrice.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram ArithmeticNormalizedProgram ArithmeticModelCarrier ArithmeticNeutralReadbackChildren ArithmeticNeutralClassifierReadback ArithmeticRelativeModelCarrier ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticCapturedBetaEndpoint.
Module ArithmeticNeutralSpineHistoryRead.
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
Local Abbreviation sx:=ArithmeticConstructedStandardReadbackSyntax.syntax_bound.
Local Abbreviation nx:=ArithmeticConstructedStandardReadbackSyntax.normal_bound.
Local Abbreviation receipt Q n x t v:=(ArithmeticNeutralClassifierReadback.receipt (syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q) n x t v).
Local Abbreviation raw Q x t y:=(fact (syntax_table Q)(Succ(syntax_bound Q)) Substitute [Zero;x;t;y]).
Definition package G Q v n x a out y b (M:derives G (conditions Q))(SW:derives G (Le (it 1100 v)(syntax_bound Q)))(NW:derives G (Le (it 1100 v)(normal_bound Q)))
 (S:row G v Substitute [Zero;x;a;y])(R:derives G (pkg b n y out))(P:derives G (pay b (it 1100 v))):derives G (receipt Q n x a out).
Proof.
 destruct S as [B [T [[mt sb] sf]]].
 assert (sub:derives G (raw Q x a y)).
 { eapply ArithmeticModelCarrier.original_fact;[eapply transitive;[exact sb|eapply transitive with (t:=it 1100 v);[apply ArithmeticTermTowerBounds.height_monotone;lia|exact SW]]|exact mt|exact (original_model _ _ M)|exact sf]. }
 assert (sp:derives G (Le (sx b)(syntax_bound Q))) by (eapply transitive with (t:=it 1100 v);[get P|exact SW]).
 assert (np:derives G (Le (nx b)(normal_bound Q))) by (eapply transitive with (t:=it 1100 v);[get P|exact NW]).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact R];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticNeutralClassifierReadback.receipt_ren.
 match goal with |-derives (?I::?K) _=>pose (f:=fun i=>3+i);pose (m:=ArithmeticSourceModelWitnesses.under_block 3 G (ArithmeticConstructedStandardReadbackSyntax.storage b) I);pose proof (here K I) as data end.
 pose proof (m _ M) as mq;rewrite conditions_rename in mq;pose proof (m _ sub) as sf2;rewrite fact_rename in sf2.
 pose proof (m _ sp) as s;cbn [rename_formula] in s;rewrite ArithmeticConstructedStandardReadbackSyntax.syntax_bound_rename in s.
 pose proof (m _ np) as nn;cbn [rename_formula] in nn;rewrite ArithmeticConstructedStandardReadbackSyntax.normal_bound_rename in nn.
 eapply (ArithmeticNeutralClassifierReadback.close _ _ _ _ _ _ _ _ _ (rn f y)(Var 0));[exact sf2|].
 eapply (ArithmeticRelativeModelCarrier.two_model_fact _ (nx(rn f b)) (normal_bound(rename_parameters f Q))(sx(rn f b))(syntax_bound(rename_parameters f Q))(Var 2)(syntax_table(rename_parameters f Q))(Var 1)(normal_table(rename_parameters f Q)) ArithmeticNormalizedProgram.ReadN _);
  first [exact nn|exact s|exact (original_model _ _ mq)|exact (normal_model _ _ mq)|get data].
Qed.
Theorem history G P Q v q n A a x r out L (M:derives G (conditions P))(N:derives G (conditions Q))(R:derives G (ready v q))
 (T:derives G (nf P (Succ n) a))(A0:derives G (nf P n x))(O:derives G (nf Q n out))(H:derives G (seen v q n A a x r out L))
 (PS:derives G (Le (syntax_bound P) v))(PN:derives G (Le (normal_bound P) v))(NN:derives G (Le n v))
 (SW:derives G (Le (it 1100 v)(syntax_bound Q)))(NW:derives G (Le (it 1100 v)(normal_bound Q))):derives G (receipt Q n x a out).
Proof.
 eapply (ArithmeticNeutralReadbackChildren.argument G P Q v q n A a x r out L _ M N R T A0 O H PS PN NN);intros J f y b m sub rr costs;rewrite ArithmeticNeutralClassifierReadback.receipt_ren.
 pose proof (m _ N) as mq;rewrite conditions_rename in mq.
 pose proof (m _ SW) as s;cbn [rename_formula] in s;rewrite ArithmeticTermTowerBounds.iterate_rename in s.
 pose proof (m _ NW) as k;cbn [rename_formula] in k;rewrite ArithmeticTermTowerBounds.iterate_rename in k.
 exact (package J (rename_parameters f Q)(rn f v)(rn f n)(rn f x)(rn f a)(rn f out) y b mq s k sub rr costs).
Qed.
End ArithmeticNeutralSpineHistoryRead.
Print Assumptions ArithmeticNeutralSpineHistoryRead.history.
