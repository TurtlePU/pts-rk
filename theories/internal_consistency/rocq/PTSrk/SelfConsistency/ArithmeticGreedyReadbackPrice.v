(** The standard readback carrier depends on nine scalar fields. Bound the
    template on variables once, before inserting any concrete model codes. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup
 ArithmeticGreedyStandardCount ArithmeticGreedyStandardReadback ArithmeticGreedySeparateReadback ArithmeticGreedyContractumScope
 ArithmeticGreedySweepHistorySyntax ArithmeticGreedyResidualReadback ArithmeticGreedyResidualEndpoint ArithmeticScopeCarrier ArithmeticAffineIterationEnvelope
 ArithmeticStandardBounds ArithmeticGreedyWalkWitness ArithmeticParallelPassObservation ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticGreedyReadbackPrice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation price:=ArithmeticGreedyResidualEndpoint.price.
Local Abbreviation walk:=ArithmeticGreedySweepHistorySyntax.carrier.
Local Abbreviation cap:=ArithmeticGreedySeparateReadback.budget.
Lemma std_sub W V N n t l f:subst_term f (ArithmeticGreedyStandardReadback.carrier W V N n t l)=
 ArithmeticGreedyStandardReadback.carrier (subst_term f W) (subst_term f V) (subst_term f N) (subst_term f n) (subst_term f t) (subst_term f l).
Proof. unfold ArithmeticGreedyStandardReadback.carrier;cbn [subst_term];rewrite ArithmeticStandardBounds.limit_subst,iterate_subst;
 unfold ArithmeticGreedyStandardReadback.data,ArithmeticGreedyStandardCount.count;cbn [subst_term];rewrite ArithmeticAffineIterationEnvelope.value_subst;reflexivity. Qed.
Lemma cap_sub W V I J N n t l f:subst_term f (cap W V I J N n t l)=cap (subst_term f W) (subst_term f V) (subst_term f I) (subst_term f J) (subst_term f N)
 (subst_term f n) (subst_term f t) (subst_term f l).
Proof. unfold cap;cbn [subst_term];rewrite std_sub,ArithmeticStandardBounds.limit_subst;reflexivity. Qed.
Lemma price_sub P q N n r f:subst_term f (price P q N n r)=price (subst_parameters f P) (sub f q) (subst_parameters f N) (subst_term f n) (subst_term f r).
Proof. unfold price,ArithmeticGreedyResidualReadback.budget;rewrite cap_sub;unfold ArithmeticGreedyContractumScope.carrier,ArithmeticGreedyContractumScope.joined.
 rewrite ArithmeticScopeCarrier.scope_limit_subst;cbn [subst_term];rewrite ArithmeticScopeCarrier.scope_limit_subst.
 unfold walk;cbn [subst_term];rewrite ArithmeticGreedyWalkWitness.width_subst;reflexivity. Qed.
Definition inputs s n:=HereditaryNormalParameters s n Zero Zero Zero Zero Zero Zero.
Definition slots U V F i:=match i with 0=>U|2=>V|4=>F|_=>Zero end.
Definition template:=price (inputs (Var 0) (Var 1)) (slots (Var 2) (Var 3) (Var 4)) (inputs (Var 5) (Var 6)) (Var 7) (Var 8).
Lemma size:height template=308. Proof. vm_compute;reflexivity. Qed.
Definition limit G P q N n r A (B:forall i,derives G (Le (nth i
 [syntax_bound P;normal_bound P;q 0;q 2;q 4;syntax_bound N;normal_bound N;n;r] Zero) A)):derives G (Le (price P q N n r) (iterate 308 A)).
Proof.
 pose proof (expression_bound template G _ A B) as h;rewrite size in h;unfold template in h;rewrite price_sub in h;exact h.
Defined.
End ArithmeticGreedyReadbackPrice.
Print Assumptions ArithmeticGreedyReadbackPrice.limit.
