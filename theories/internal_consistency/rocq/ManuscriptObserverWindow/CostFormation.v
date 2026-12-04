(** A measured row certifies formation of the actual result, even when
    the incoming observer has no separately supplied formation receipt. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import CostBounds Payment.
From ManuscriptObserverWindow Require FormationWindow.
From ObserverExpansion Require Rows OriginalApp TokenFlow.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation row X T:=(fact T(Succ X)).
Definition target (e:env):=And(CostProgram.model(e 0)(e 1))(FormationWindow.receiver e).
Lemma target_sub e:subst_formula e(target Var)=target e.
Proof. unfold target;cbn[subst_formula];rewrite Payment.model_sub,FormationWindow.receiver_sub;reflexivity. Qed.
Definition form (b:bool):=Imp(Le(Var 0)(Var 10))(row(Var 6)(Var 7)(op true b)[Var 0]).
Definition weight (b:bool):=Imp(Le(Var 0)(Var 12))(row(Var 8)(Var 9)(op true b)[Var 0]).
Lemma form_at e b q p:result form b e [q;p]=Imp(Le q(e 8))(row(e 4)(e 5)(op true b)[q]).
Proof. unfold result,form;cbn[subst_formula];rewrite fact_subst;reflexivity. Qed.
Lemma weight_at e b q d p k:result weight b e [q;d;p;k]=Imp(Le q(e 8))(row(e 4)(e 5)(op true b)[q]).
Proof. unfold result,weight;cbn[subst_formula];rewrite fact_subst;reflexivity. Qed.
Local Ltac small:=first[apply ArithmeticPairDeductions.left_bound|apply ArithmeticPairDeductions.right_bound|
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound];
 first[apply ArithmeticPairDeductions.left_bound|apply ArithmeticPairDeductions.right_bound]].
Local Ltac fit B:=lazymatch type of B with derives _ (Le ?q _)=>first[exact B|eapply transitive with(t:=q);[apply ArithmeticCallBounds.forget_successor;first[apply ArithmeticPairDeductions.left_bound|apply ArithmeticPairDeductions.right_bound]|exact B]] end.
Local Ltac child G e I C idx b mode pred at0 B:=
 let c:=constr:(C idx _ _ eq_refl) in lazymatch type of c with derives _ (fact _ _ _ ?ys)=>
 let h:=fresh in pose proof(here_prior G false mode pred e _ b ys I eq_refl ltac:(small) c) as h;
 cbn[fm wt snd] in h;rewrite at0 in h;eapply imp_elim;[apply under;exact h|fit B] end.
Local Ltac start view M B:=
 rewrite target_sub in M;cbn[head_at output fm wt snd];rewrite view;apply imp_intro;
 lazymatch goal with |-derives (?A::?G) _=>pose proof(here G A) as B end.
Local Ltac model0 M:=apply under;exact(and_left _ _ _(and_right _ _ _ M)).
Local Ltac room0 M:=apply under;exact(and_right _ _ _(and_right _ _ _ M)).
Local Ltac ground M B:=eapply TokenFlow.ground;[model0 M|eapply FormationWindow.scope_room;[room0 M|exact B]].
Local Ltac empty0 M:=eapply Rows.nil_domain;[model0 M|room0 M|exact tt].
Local Ltac arrow0 M B:=eapply OriginalApp.arrow;[model0 M| | |eapply FormationWindow.scope_room;[room0 M|exact B]].
Local Ltac cons0 M B:=eapply Rows.cons_domain;[model0 M|room0 M|cbn[Rows.fits];repeat split;first[exact tt|fit B]| |].
Lemma mass_cases:cases false true (target Var) form.
Proof.
 intros b i legal;destruct b,i;cbn[group In] in legal;try solve[exfalso;intuition discriminate];intros G e M C D I.
 - start form_at M B. ground M B.
 - start form_at M B. arrow0 M B;[child G e I C 1 true true form form_at B|child G e I C 0 false true form form_at B].
 - start form_at M B. empty0 M.
 - start form_at M B. cons0 M B;[child G e I C 0 true true form form_at B|child G e I C 1 false true form form_at B].
Qed.
Definition parameters U K W T R m B:=with_fields[U;K;Zero;Zero;W;T;R;m;B](fun _=>Zero).
Theorem from_mass G U K W T R m B b q p (old:derives G(CostProgram.model U K))
 (new:derives G(ObservationProgram.model W R m T))(room:Rows.room G W B)
 (P:derives G(ask K U(fm b q p)))(bound:derives G(Le q B)):derives G(row W T(op true b)[q]).
Proof.
 pose (e:=parameters U K W T R m B).
 pose proof(RowInduction.run false true (target Var) form ltac:(intro;apply bounded_imp;[apply bounded_le|apply fact_bounded])
 mass_cases G e b [q;p] eq_refl old ltac:(rewrite target_sub;exact(and_intro _ _ _ old(and_intro _ _ _ new room))) P) as h.
 rewrite form_at in h;exact(imp_elim _ _ _ h bound).
Qed.
Local Ltac mass_child e M C idx B b:=eapply(from_mass _ (e 0)(e 1)(e 4)(e 5)(e 6)(e 7)(e 8)b);
 [apply under;exact(and_left _ _ _ M)|model0 M|room0 M|apply under;exact(C idx _ _ eq_refl)|fit B].
Lemma weight_cases:cases false false (target Var) weight.
Proof.
 intros b i legal;destruct b,i;cbn[group In] in legal;try solve[exfalso;intuition discriminate];intros G e M C D I.
 - start weight_at M B. ground M B.
 - start weight_at M B. mass_child e M C 0 B true.
 - start weight_at M B. arrow0 M B;[child G e I C 1 true false weight weight_at B|mass_child e M C 0 B false].
 - start weight_at M B. mass_child e M C 0 B true.
 - start weight_at M B. empty0 M.
 - start weight_at M B. cons0 M B;[child G e I C 0 true false weight weight_at B|child G e I C 1 false false weight weight_at B].
Qed.
Theorem from_weight G U K W T R m B b q d p k (old:derives G(CostProgram.model U K))
 (new:derives G(ObservationProgram.model W R m T))(room:Rows.room G W B)
 (P:derives G(ask K U(wt b q d p k)))(bound:derives G(Le q B)):derives G(row W T(op true b)[q]).
Proof.
 pose (e:=parameters U K W T R m B).
 pose proof(RowInduction.run false false (target Var) weight ltac:(intro;apply bounded_imp;[apply bounded_le|apply fact_bounded])
 weight_cases G e b [q;d;p;k] eq_refl old ltac:(rewrite target_sub;exact(and_intro _ _ _ old(and_intro _ _ _ new room))) P) as h.
 rewrite weight_at in h;exact(imp_elim _ _ _ h bound).
Qed.
Print Assumptions from_weight.
