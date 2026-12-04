(** Object-arithmetic presentation of all the inputs at the firing site. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution
 ArithmeticRelativeHornSyntax ArithmeticBinaryConstructors.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPositiveRouting Require HitTyping RoundBudget Principal Recursion.
From ManuscriptPositiveDescent Require Nodes.
From ManuscriptHitCommon Require Edge.
From ManuscriptHitSite Require Physical.
From ManuscriptOperandWeakening Require Result.
From ManuscriptPricedFire Require Frame.
From ManuscriptPricedFireClosed Require SiteMatrix.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Definition clauses (e a t:env):=[HitTyping.models e;RoundBudget.funding e;SiteMatrix.input e a t;
 Frame.fn e a t;Frame.val e a t;Frame.forward e a t;
 Composition.ticket(e 20)(a 9)(t 11);Composition.ticket(e 20)(a 10)(t 12);Composition.ticket(e 20)(a 10)(t 15)].
Definition input e a t:=SiteMatrix.all_of(clauses e a t).
Theorem unpack G e a t (row:derives G(input e a t)):Frame.input G e a t.
Proof.
 pose(get:=fun i A (at_i:nth_error(clauses e a t)i=Some A)=>SiteMatrix.select G _ i A at_i row).
 exact(Frame.Build_input _ _ _ _ (get 0 _ eq_refl)(get 1 _ eq_refl)(SiteMatrix.unpack _ _ _ _(get 2 _ eq_refl))
  (get 3 _ eq_refl)(get 4 _ eq_refl)(get 5 _ eq_refl)(get 6 _ eq_refl)(get 7 _ eq_refl)(get 8 _ eq_refl)).
Qed.
Theorem pack G e a t (s:Frame.input G e a t):derives G(input e a t).
Proof. destruct s as [M F site op u path po pu pe];unfold input,clauses,SiteMatrix.all_of;cbn [fold_right].
 repeat first[assumption|exact(SiteMatrix.pack _ _ _ _ site)|apply eq_reflexivity|apply and_intro]. Qed.
Lemma models_small e:bounded(HitTyping.models e).
Proof.
 unfold HitTyping.models,HitTyping.receiving,HitTyping.inputs,HitTyping.widths,ManuscriptPositiveDescent.Nodes.ready.
 repeat lazymatch goal with
 | |-bounded(And _ _)=>apply bounded_and
 | |-bounded(Le _ _)=>apply bounded_le
 | |-bounded(model _ _ _)=>apply ArithmeticHornModelSubstitution.original_model_bounded
 | |-bounded _=>solve[apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded]
 end.
Qed.
Theorem small e a t:bounded(input e a t).
Proof.
 unfold input,clauses,SiteMatrix.all_of;cbn [fold_right];apply bounded_and;[apply models_small|].
 apply bounded_and;[unfold RoundBudget.funding;repeat first[apply bounded_eq|apply bounded_le|apply bounded_and]|].
 apply bounded_and;[apply SiteMatrix.small|].
 do 2(apply bounded_and;[apply bounded_and;apply fact_bounded|]).
 apply bounded_and;[apply bounded_and;[apply fact_bounded|apply bounded_and;apply fact_bounded]|].
 do 3(apply bounded_and;[apply bounded_le|]);apply bounded_eq.
Qed.
Lemma site_ren e a t f:rename_formula f(SiteMatrix.input e a t)=SiteMatrix.input(act f e)(act f a)(act f t).
Proof.
 unfold SiteMatrix.input,SiteMatrix.clauses,SiteMatrix.all_of;cbn [fold_right rename_formula].
 rewrite !Recursion.incoming_ren,!Recursion.pass_ren,Recursion.link_ren,!fact_rename,Principal.cert_ren,Principal.product_ren.
 unfold TypingProgram.ap;rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity.
Qed.
Lemma input_ren e a t f:rename_formula f(input e a t)=input(act f e)(act f a)(act f t).
Proof.
 unfold input,clauses,SiteMatrix.all_of;cbn [fold_right rename_formula].
 rewrite HitTyping.models_ren,Physical.funds_ren,site_ren.
 unfold Frame.fn,Frame.val,HitTyping.pair;rewrite !Result.pair_ren,Principal.product_ren.
 unfold Frame.forward,Edge.rows,Edge.code,Edge.tree;cbn [rename_formula];rewrite !fact_rename;reflexivity.
Qed.
Print Assumptions unpack.
Print Assumptions small.
