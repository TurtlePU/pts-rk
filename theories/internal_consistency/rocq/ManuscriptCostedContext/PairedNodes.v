(** Rebuild a changed context directly in its receiving tables. The cost
    rule funds all newly written proof codes, also at zero cost for nil. *)
From Stdlib Require Import List.
From ManuscriptCostedContext Require Import WindowWrite.
From ManuscriptObservationCost Require Import Envelope.
From ManuscriptObserverWindow Require CostWindow AcceptedWindow ReplayNodes CostFormation.
From ObserverExpansion Require Rows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation cell:=(binary GExtend).
Local Abbreviation aw:=(unary CAbstraction).
Local Abbreviation nilc:=(atom GEmpty).
Section Nodes.
Variables (G:list formula)(R m X O Y K z n:term).
Hypotheses (obs:derives G(ObservationProgram.model X R m O))(cost:derives G(CostProgram.model Y K))
 (room:raw_room G X z n)(space:derives G(Le(CostWindow.width n)Y)).
Local Ltac insert op r Q D b p k B kids:=
 eapply(WindowWrite.write G Y K n b Q D p k op (Formation.regs r));[exact cost|exact space|reflexivity|exact kids|exact B].
Local Ltac price_fields shape W B:=
 let F:=fresh in pose proof(WindowWrite.fields _ _ _ _ _ _ _ _ _ cost W B) as F;
 lazymatch type of F with Rows.fits _ _ [?q;?d;_;_]=>
 cbn[Rows.fits];repeat split;first [exact tt|
 apply WindowWrite.syntax;first[exact(Rows.field_at _ _ _ 0 shape)|exact(Rows.field_at _ _ _ 1 shape)|exact(Rows.field_at _ _ _ 2 shape)|exact(Rows.field_at _ _ _ 3 shape)]|
 apply WindowWrite.code;lazymatch goal with |-derives _ (Le ?x _)=>
 first[eapply transitive with(t:=q);[ReplayNodes.subterm G x q|exact(Rows.field_at _ _ _ 0 F)]|
 eapply transitive with(t:=d);[ReplayNodes.subterm G x d|exact(Rows.field_at _ _ _ 1 F)]] end] end.
Lemma lambda a E A b xs q d x p h (shape:Rows.fits G z[a;E;A;b])
 (dom:derives G(ask K Y(fm false xs x)))
 (body:derives G(accepted X O Y K true a(cell E xs)b q d p h))(B:derives G(Le(Add(mass_arrow x p)h)n)):
 derives G(accepted X O Y K true a E(binary TLam A b)(pair_term xs q)(aw d)(mass_arrow x p)(Add(mass_arrow x p)h)).
Proof.
 assert(W:derives G(ask K Y(wt true(pair_term xs q)(aw d)(mass_arrow x p)(Add(mass_arrow x p)h)))).
 { insert CostProgram.lambda [xs;q;d;x;p;h] (pair_term xs q) (aw d) true (mass_arrow x p) (Add(mass_arrow x p)h) B (dom,(and_right _ _ _ body,tt)). }
 apply and_intro;[|exact W]. eapply Rows.abstraction;[exact obs|exact room|price_fields shape W B|exact(and_left _ _ _ body)].
Qed.
Lemma application a E f u q xs df ds x p h j (shape:Rows.fits G z[a;E;f;u])
 (mass:derives G(ask K Y(fm true q p)))
 (head:derives G(accepted X O Y K true a E f(pair_term xs q)df(mass_arrow x p)h))
 (tail:derives G(accepted X O Y K false a E u xs ds x j))(B:derives G(Le(cost_app p h j)n)):
 derives G(accepted X O Y K true a E(binary TApp f u)q(pair_term xs(pair_term df ds))p(cost_app p h j)).
Proof.
 assert(W:derives G(ask K Y(wt true q(pair_term xs(pair_term df ds))p(cost_app p h j)))).
 { insert CostProgram.application [q;xs;df;ds;p;x;h;j] q (pair_term xs(pair_term df ds)) true p (cost_app p h j) B
    (mass,(and_right _ _ _ head,(and_right _ _ _ tail,tt))). }
 apply and_intro;[|exact W]. eapply Rows.application;[exact obs|exact room|price_fields shape W B| |exact(and_left _ _ _ head)|exact(and_left _ _ _ tail)].
 eapply(CostFormation.from_weight _ Y K X O R m (AcceptedWindow.fields z n)false);[exact cost|exact obs|exact room|exact(and_right _ _ _ tail)|].
 pose proof(WindowWrite.fields _ _ _ _ _ _ _ _ _ cost W B) as F;apply WindowWrite.code.
 eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|exact(Rows.field_at _ _ _ 1 F)].
Qed.
Lemma cons a E t q xs d ds v x h j (shape:Rows.fits G z[a;E;t])
 (head:derives G(accepted X O Y K true a E t q d v h))(tail:derives G(accepted X O Y K false a E t xs ds x j))
 (B:derives G(Le(Add h j)n)):
 derives G(accepted X O Y K false a E t(pair_term q xs)(pair_term d ds)(Add v x)(Add h j)).
Proof.
 assert(W:derives G(ask K Y(wt false(pair_term q xs)(pair_term d ds)(Add v x)(Add h j)))).
 { insert CostProgram.more_args [q;xs;d;ds;v;x;h;j] (pair_term q xs) (pair_term d ds) false (Add v x) (Add h j) B
    (and_right _ _ _ head,(and_right _ _ _ tail,tt)). }
 apply and_intro;[|exact W]. eapply Rows.cons_args;[exact obs|exact room|price_fields shape W B|exact(and_left _ _ _ head)|exact(and_left _ _ _ tail)].
Qed.
Lemma nil a E t (shape:Rows.fits G z[a;E;t]):derives G(accepted X O Y K false a E t nilc nilc Zero Zero).
Proof. apply and_intro.
 - eapply Rows.nil_args;[exact obs|exact room|]. cbn[Rows.fits];repeat split;first[exact tt|apply WindowWrite.syntax;
   first[exact(Rows.field_at _ _ _ 0 shape)|exact(Rows.field_at _ _ _ 1 shape)|exact(Rows.field_at _ _ _ 2 shape)]].
 - eapply(WindowWrite.write _ _ _ n false _ _ _ _ CostProgram.no_args Var);[exact cost|exact space|reflexivity|exact tt|apply zero].
Qed.
End Nodes.
Print Assumptions lambda.
Print Assumptions application.
Print Assumptions cons.
