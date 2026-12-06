(** A single structural ceiling pays for every subcall of a written cost
    derivation. Replaying those subcalls preserves both numeric outputs. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import Envelope.
From PTSrk.SelfConsistency Require Import ArithmeticStructuralCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Definition width k:=pair_term(numeral 32)(tuple_term(repeat(output_field k)4)).
Definition setting (e:env):=And(CostProgram.model(e 0)(e 1))(And(CostProgram.model(e 4)(e 5))(Le(width(e 6))(e 4))).
Lemma setting_sub e:subst_formula e(setting Var)=setting e.
Proof. unfold setting;cbn[subst_formula];rewrite !Payment.model_sub;reflexivity. Qed.
Lemma pay G U k o xs (R:derives G(Le(width k)U))(L:length xs<=4)
 (F:forall x,In x xs->derives G(Le x(output_field k))):derives G(Le(invoke o xs)U).
Proof. eapply transitive with(t:=width k);[apply ArithmeticStructuralCallBounds.pair_monotone;[apply ArithmeticNumeralDeductions.order;destruct o;cbn;lia|
 apply tuple_room;assumption]|exact R]. Qed.
Local Ltac listed I xs:=lazymatch xs with
 | ?a::?rest=>lazymatch goal with |-derives _ (Le ?x _)=>destruct(Construct.term_eq_dec x a) as [->|?];[assumption|listed I rest] end
 | []=>exfalso;cbn in I;intuition congruence end.
Lemma form_pay G e b q p (M:derives G(setting e))(B:derives G(Le p(e 6)))
 (P:derives G(ask(e 1)(e 0)(fm b q p))):derives G(Le(request(fm b q p))(e 4)).
Proof.
 pose proof(CostBounds.mass_bounds _ _ _ _ _ _ (and_left _ _ _ M) P) as F.
 assert(Q:derives G(Le q(output_field(e 6)))) by (eapply transitive;[apply ceiling;exact(and_right _ _ _(and_right _ _ _ F))|apply common_limit,B]).
 assert(N:derives G(Le p(output_field(e 6)))) by (eapply transitive;[exact B|apply price_in_limit]).
 apply pay with(k:=e 6);[exact(and_right _ _ _(and_right _ _ _ M))|cbn;lia|intros x I;listed I [q;p]].
Qed.
Lemma weight_pay G e b q d p k (M:derives G(setting e))(B:derives G(Le k(e 6)))
 (P:derives G(ask(e 1)(e 0)(wt b q d p k))):derives G(Le(request(wt b q d p k))(e 4)).
Proof.
 pose proof(CostBounds.weight_bounds _ _ _ _ _ _ _ _ (and_left _ _ _ M) P) as F.
 pose proof(and_right _ _ _ F) as J. pose proof(transitive _ _ _ _ (and_left _ _ _ J) B) as pk.
 assert(Q:derives G(Le q(output_field(e 6)))) by (eapply transitive;[apply ceiling;exact(and_right _ _ _(and_right _ _ _(and_left _ _ _ F)))|apply common_limit,pk]).
 assert(D:derives G(Le d(output_field(e 6)))) by (eapply transitive;[apply ceiling;exact(and_right _ _ _(and_right _ _ _ J))|apply common_limit,B]).
 pose proof(transitive _ _ _ _ pk (price_in_limit G(e 6))) as pm.
 pose proof(transitive _ _ _ _ B (price_in_limit G(e 6))) as km.
 apply pay with(k:=e 6);[exact(and_right _ _ _(and_right _ _ _ M))|cbn;lia|intros x I;listed I [q;d;p;k]].
Qed.
Definition form (b:bool):=Imp(Le(Var 1)(Var 8))(ask(Var 7)(Var 6)(fm b(Var 0)(Var 1))).
Definition weight (b:bool):=Imp(Le(Var 3)(Var 10))(ask(Var 9)(Var 8)(wt b(Var 0)(Var 1)(Var 2)(Var 3))).
Lemma form_at b e q p:result form b e [q;p]=Imp(Le p(e 6))(ask(e 5)(e 4)(fm b q p)).
Proof. unfold result,form,ask,fm;cbn[subst_formula fst snd];rewrite fact_subst;reflexivity. Qed.
Lemma weight_at b e q d p k:result weight b e [q;d;p;k]=Imp(Le k(e 6))(ask(e 5)(e 4)(wt b q d p k)).
Proof. unfold result,weight,ask,wt;cbn[subst_formula fst snd];rewrite fact_subst;reflexivity. Qed.
Local Ltac contained x parent:=
 first[unify x parent;apply reflexive|
 lazymatch parent with
 | Succ ?a=>eapply transitive with(t:=a);[contained x a|apply successor_right,reflexive]
 | Add ?a ?b=>first[eapply transitive with(t:=a);[contained x a|apply ArithmeticAdditionCancellation.extend_right]|
   eapply transitive with(t:=b);[contained x b|apply ArithmeticDigitBounds.extend_left]] end].
Local Ltac from_head B:=lazymatch goal with |-derives _ (Le ?x _)=>lazymatch type of B with derives _ (Le ?k _)=>
 eapply transitive;[contained x k|exact B] end end.
Local Ltac shrink:= first [apply ArithmeticPairDeductions.left_bound|apply ArithmeticPairDeductions.right_bound|
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound];
 first[apply ArithmeticPairDeductions.left_bound|apply ArithmeticPairDeductions.right_bound]].
Local Ltac child G e I C idx b mode pred view B:=
 let c:=constr:(C idx _ _ eq_refl) in lazymatch type of c with derives _ (fact _ _ _ ?ys)=>
 let h:=fresh in pose proof(here_prior G false mode pred e _ b ys I eq_refl ltac:(shrink) c) as h;
 cbn[fm wt snd] in h;rewrite view in h;eapply imp_elim;[apply under;exact h|from_head B] end.
Local Ltac begin_case pred:=rewrite setting_sub in *;cbn[head_at output fm wt snd];rewrite pred;apply imp_intro.
Local Ltac install_head e op M:=eapply(Construct.write _ (e 4)(e 5) op Var);
 [apply under;exact(and_left _ _ _(and_right _ _ _ M))|cbn[children facts]|].
Local Ltac bound_as G B:=lazymatch goal with |-derives (?h::G) _ =>pose proof(here G h) as B end.
Lemma form_cases:cases false true (setting Var) form.
Proof.
 intros b k in_group;destruct b,k;cbn[group In] in in_group;try solve[exfalso;intuition discriminate];
 intros G e M C D I;begin_case form_at.
 - install_head e ground M;[exact tt|eapply(form_pay _ e true);[apply under;exact M|apply here|apply under;exact D]].
 - bound_as G B. unfold mass_arrow in B.
   install_head e arrow M;[split;[child G e I C 0 false true form form_at B|split;[child G e I C 1 true true form form_at B|exact tt]]|
   eapply(form_pay _ e true);[apply under;exact M|exact B|apply under;exact D]].
 - install_head e empty M;[exact tt|eapply(form_pay _ e false);[apply under;exact M|apply here|apply under;exact D]].
 - bound_as G B. install_head e cons M;[split;[child G e I C 0 true true form form_at B|split;[child G e I C 1 false true form form_at B|exact tt]]|
   eapply(form_pay _ e false);[apply under;exact M|exact B|apply under;exact D]].
Qed.
Lemma copy_mass G e b q p (M:derives G(setting e))(old:derives G(globals false e))
 (P:derives G(ask(e 1)(e 0)(fm b q p)))(B:derives G(Le p(e 6))):derives G(ask(e 5)(e 4)(fm b q p)).
Proof.
 pose proof(run false true (setting Var) form ltac:(intro;apply bounded_imp;[apply bounded_le|apply fact_bounded])
 form_cases G e b [q;p] eq_refl old ltac:(rewrite setting_sub;exact M) P) as h.
 rewrite form_at in h;exact(imp_elim _ _ _ h B).
Qed.
Definition parameters U K W T n:=with_fields[U;K;Zero;Zero;W;T;n](fun _=>Zero).
Theorem same_mass G U K W T n b q p (old:derives G(CostProgram.model U K))
 (new:derives G(CostProgram.model W T))(room:derives G(Le(width n)W))
 (P:derives G(ask K U(fm b q p)))(B:derives G(Le p n)):derives G(ask T W(fm b q p)).
Proof. eapply(copy_mass G(parameters U K W T n));[exact(and_intro _ _ _ old(and_intro _ _ _ new room))|exact old|exact P|exact B]. Qed.
Local Ltac mass e C M B idx b:=eapply(same_mass _ (e 0)(e 1)(e 4)(e 5)(e 6)b);
 [apply under;exact(and_left _ _ _ M)|apply under;exact(and_left _ _ _(and_right _ _ _ M))|apply under;exact(and_right _ _ _(and_right _ _ _ M))|
 apply under;exact(C idx _ _ eq_refl)|from_head B].
Local Ltac cost_head e b M B D:=eapply(weight_pay _ e b);[apply under;exact M|exact B|apply under;exact D].
Lemma weight_cases:cases false false (setting Var) weight.
Proof.
 intros b k in_group;destruct b,k;cbn[group In] in in_group;try solve[exfalso;intuition discriminate];
 intros G e M C D I;begin_case weight_at.
 - bound_as G B. install_head e sort_leaf M;[exact tt|cost_head e true M B D].
 - bound_as G B. install_head e var_leaf M;[split;[mass e C M B 0 true|exact tt]|cost_head e true M B D].
 - bound_as G B. unfold mass_arrow in B.
   install_head e lambda M;[split;[mass e C M B 0 false|split;[child G e I C 1 true false weight weight_at B|exact tt]]|cost_head e true M B D].
 - bound_as G B. unfold cost_app in B.
   install_head e application M;[split;[mass e C M B 0 true|split;[child G e I C 1 true false weight weight_at B|
   split;[child G e I C 2 false false weight weight_at B|exact tt]]]|cost_head e true M B D].
 - bound_as G B. install_head e no_args M;[exact tt|cost_head e false M B D].
 - bound_as G B. install_head e more_args M;[split;[child G e I C 0 true false weight weight_at B|
   split;[child G e I C 1 false false weight weight_at B|exact tt]]|cost_head e false M B D].
Qed.
Theorem same_cost G U K W T n b q d p k (old:derives G(CostProgram.model U K))
 (new:derives G(CostProgram.model W T))(room:derives G(Le(width n)W))
 (P:derives G(ask K U(wt b q d p k)))(B:derives G(Le k n)):derives G(ask T W(wt b q d p k)).
Proof.
 pose(e:=parameters U K W T n).
 pose proof(RowInduction.run false false (setting Var) weight ltac:(intro;apply bounded_imp;[apply bounded_le|apply fact_bounded])
 weight_cases G e b [q;d;p;k] eq_refl old ltac:(rewrite setting_sub;exact(and_intro _ _ _ old(and_intro _ _ _ new room))) P) as h.
 rewrite weight_at in h;exact(imp_elim _ _ _ h B).
Qed.
Print Assumptions same_mass.
Print Assumptions same_cost.
