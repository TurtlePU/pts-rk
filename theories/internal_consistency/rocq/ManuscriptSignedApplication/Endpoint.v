(** Original rule 14, with independent converted typing occurrences at both
    endpoints. The physical child list alone determines both history keys. *)
From Stdlib Require Import List Lia.
From ManuscriptSignedApplication Require Site Node Decompose.
From ManuscriptAnnotatedEquality Require Query Fold Clock.
From ManuscriptFinalConv Require Evidence.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptTaggedProduct Require Principal.
From ManuscriptArithmeticDecoration Require TagInductionChildren.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourceJudgmentFields ArithmeticBinaryConstructors ArithmeticTypedSourceApplicationRules
 ArithmeticSourcePremiseInduction ArithmeticInductionSyntax ArithmeticCallSyntax ArithmeticCallCongruence.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation t:=Query.trace.
Local Abbreviation rn:=rename_term.
Local Abbreviation ap:=(binary TApp).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation k:=RuleGraph.application_eq.
Definition label(a:env):=ej(a 0)(a 1)(ap(a 6)(a 8))(ap(a 7)(a 9))(a 10).
Lemma label_ren a f:rn f(label a)=label(act f a).
Proof. unfold label;rewrite ArithmeticTypedSourceApplicationRules.ej_rename,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma task_ren e c j f:rename_formula f(Query.task e c j)=Query.task(act f e)(rn f c)(rn f j).
Proof. rewrite <-Query.value,ArithmeticSourcePremiseInduction.result_rename,Query.value;reflexivity. Qed.
Lemma history_ren e c f:rename_formula f(Fold.history e c)=Fold.history(act f e)(rn f c).
Proof. unfold Fold.history;rewrite ArithmeticInductionSyntax.before_rename,ArithmeticSourcePremiseInduction.property_rename;reflexivity. Qed.
Lemma at_query G e c a p q (v:env)(world:Fold.world G e)(past:derives G(Fold.history e c))
 (two:Node.ports G e c a p q)(asked:derives G(Query.inputs e c(label a)v)):derives G(Query.output e v).
Proof.
 pose(shape:=and_left _ _ _ asked). pose(rest:=and_right _ _ _ asked).
 destruct(ArithmeticSourceJudgmentFields.ej_fields _ _ _ _ _ _ _ _ _ _ _ shape)as [d [D [s [r cls]]]].
 pose(decoded:=and_left _ _ _ rest). pose(caps:=and_right _ _ _ rest).
 pose(bank:=and_right _ _ _(and_right _ _ _ caps)). pose(sides:=and_right _ _ _(and_right _ _ _ bank)).
 pose(dep:=ArithmeticEquality.symmetry _ _ _ d). pose(ctx:=ArithmeticEquality.symmetry _ _ _ D).
 pose(L:=Decompose.aligned G e _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ sides)dep ctx(ArithmeticEquality.symmetry _ _ _ s)).
 pose(R:=Decompose.aligned G e _ _ _ _ _ _ _ _ _ _ _ (and_right _ _ _ sides)dep ctx(ArithmeticEquality.symmetry _ _ _ r)).
 pose(dn:=two_equal _ _ _ _ _ _ _ _ dep(eq_reflexivity _ _)decoded).
 pose(g:=Site.Gate G e c(a 0)(v 5)(v 16)world past(and_left _ _ _ caps)(and_left _ _ _(and_right _ _ _ caps))
  (and_left _ _ _ bank)(and_left _ _ _(and_right _ _ _ bank))dn).
 exact(Node.at_sides G e c a p q _ _ _ _ _ _ _ _ _ _ _ _ g two L R).
Qed.
Theorem rule:Fold.branch RuleGraph.application_eq.
Proof.
 intros G e c a cs world past root kids guards tests.
 change(derives G(Query.task e c(label a))).
 pose(js:=[ej(a 0)(a 1)(a 6)(a 7)(pi(a 4)(a 5));ej(a 0)(a 1)(a 8)(a 9)(a 4)]).
 eapply(TagInductionChildren.open_list 2 G(e 0)(e 1)cs js _ eq_refl(Fold.old _ _ world)kids).
 intros J f m ps len same rows;rewrite task_ren,label_ren.
 pose proof(m _ root)as shape;cbn [rename_formula]in shape;rewrite !ArithmeticCallSyntax.pair_rename in shape.
 assert(full:derives J(Eq(pair_term(rn f(RuleGraph.label k a))(pair_term(rn f(RuleGraph.key k a))(codes ps)))(rn f c))).
 { eapply ArithmeticEquality.transitivity;[|exact shape];apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact same]. }
 pose proof(rows 0 ltac:(lia))as l;pose proof(rows 1 ltac:(lia))as r;cbn [js nth]in l,r.
 rewrite ArithmeticTypedSourceApplicationRules.ej_rename,ArithmeticBinaryConstructors.binary_rename in l.
 rewrite ArithmeticTypedSourceApplicationRules.ej_rename in r.
 pose(two:=Node.Ports J(act f e)(rn f c)(act f a)(nth 0 ps Zero)(nth 1 ps Zero)l r
  (Principal.strict _ _ _ _ _ 0 full)(Principal.strict _ _ _ _ _ 1 full)).
 pose(w:=Fold.move _ _ _ _ m world). pose proof(m _ past)as hist;rewrite history_ren in hist.
 apply Query.put;intros I g u v fit asked;rewrite label_ren in asked.
 pose proof(u _ hist)as prior;rewrite history_ren in prior.
 exact(at_query I (act g(act f e))_ (act g(act f a))_ _ v(Fold.move _ _ _ _ u w)prior(Node.move _ _ _ _ _ _ _ _ u two)asked).
Qed.
Check rule : Fold.branch RuleGraph.application_eq.
Print Assumptions rule.
