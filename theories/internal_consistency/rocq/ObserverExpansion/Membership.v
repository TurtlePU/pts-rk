(** Any member of a checked domain is a formed token. The same paid bank
    can receive the demands of arbitrarily many smaller original banks. *)
From Stdlib Require Import List.
From ObserverExpansion Require Export Bank Domain.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticPairDeductions ArithmeticCallBounds ArithmeticFactTransport ArithmeticCallSyntax ArithmeticFormulaActions ArithmeticSuccessorDeductions.
From PTSrk.FiniteObservations Require Import ArgumentSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticInductionSyntax.ArithmeticInductionSyntax.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation row V H :=(fact H(Succ V)).
Definition test V H q xs:=Imp(row V H Context[xs])(Imp(row V H Maximum[xs;q])(row V H Scope[q])).
Definition property V H q:=test(sh V)(sh H)(sh q)(Var 0).
Lemma instance V H q xs:inst xs(property V H q)=test V H q xs.
Proof. unfold inst,property,test;cbn[subst_formula];rewrite !fact_subst;cbn[map subst_term replace_zero];now rewrite !instantiate_shift_term. Qed.
Lemma prop_ren V H q f:rename_formula(lift_rename f)(property V H q)=property(rn f V)(rn f H)(rn f q).
Proof. unfold property,test;cbn[rename_formula];rewrite !fact_rename;cbn[map rename_term];now rewrite !ArithmeticFormulaActions.rename_shift. Qed.
Lemma step G V R m H q xs (md:derives G(ObservationProgram.model V R m H))
 (ih:derives G(before(property V H q)xs)) (formed:derives G(row V H Context[xs])) (hit:derives G(row V H Maximum[xs;q])):
 derives G(row V H Scope[q]).
Proof. eapply split_domain;[exact md|exact formed| |].
 - intros J f mv eq;apply false_elim. pose proof(mv _ md) as h;rewrite ArgumentSelection.model_rename in h.
   pose proof(mv _ hit) as l;rewrite fact_rename in l.
   eapply ObservationCases.empty_absurd;[exact h|].
   eapply (ArithmeticFactTransport.transport _ _ _ _ [rn f xs;rn f q]);[repeat split;first[apply symmetry;exact eq|apply eq_reflexivity|exact tt]|exact l].
 - intros J f t ts mv eq tok tail;rewrite fact_rename.
   pose proof(mv _ ih) as p;rewrite before_rename,prop_ren in p.
   pose proof(mv _ md) as h;rewrite ArgumentSelection.model_rename in h.
   pose proof(mv _ hit) as l;rewrite fact_rename in l.
   eapply or_elim;[eapply (ObservationCases.membership _ _ _ _ _ t ts (rn f q));[exact h|]| |].
   + eapply (ArithmeticFactTransport.transport _ _ _ _ [rn f xs;rn f q]);[repeat split;first[apply symmetry;exact eq|apply eq_reflexivity|exact tt]|exact l].
   + eapply (ArithmeticFactTransport.transport _ _ _ _ [t]);[split;[apply here|exact tt]|apply under;exact tok].
   + pose proof(ArithmeticPrefixRules.use_row J _ _ ts p (right_equality _ _ _ _ eq (ArithmeticPairDeductions.right_bound _ _ _))) as prev.
     rewrite instance in prev;eapply imp_elim;[apply under;exact(imp_elim _ _ _ prev tail)|apply here].
Qed.
Theorem formed_member G V R m H xs q (md:derives G(ObservationProgram.model V R m H))
 (formed:derives G(row V H Context[xs])) (hit:derives G(row V H Maximum[xs;q])):derives G(row V H Scope[q]).
Proof. assert(all:derives G(All(property V H q))).
 { apply ArithmeticStrongInduction.course_of_values;[unfold property,test;repeat first[apply bounded_imp|apply fact_bounded]|].
   apply all_intro,imp_intro,imp_intro,imp_intro;eapply step.
   - do 3 apply under;pose proof(renaming _ _ S md) as h;rewrite ArgumentSelection.model_rename in h;exact h.
   - do 2 apply under;unfold past,insert;rewrite prop_ren;apply here.
   - apply under,here.
   - apply here. }
 pose proof(all_elim _ _ xs all) as h;rewrite instance in h;exact(imp_elim _ _ _ (imp_elim _ _ _ h formed)hit).
Qed.
Lemma offer G z q d (small:derives G(Le d(bound z))) (o:derives G(obs z q d)):derives G(witness z q).
Proof. apply (ex_intro _ _ d);unfold witness,BEx,inst,obs,observes,act;cbn[subst_formula];rewrite fact_subst;
 cbn[map subst_term replace_zero];rewrite !instantiate_shift_term;apply and_intro;assumption. Qed.
Lemma wit_ren z q f:rename_formula f(witness z q)=witness(act f z)(rn f q).
Proof. unfold witness,obs,observes,BEx;cbn[rename_formula];rewrite fact_rename;cbn[map rename_term];unfold act;rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Theorem receives G z V K xs ds pool q
 (md:derives G(ObservationProgram.model V(z 6)(z 7)K)) (big:derives G(valid z))
 (small:derives G(Le V(bound z)))
 (cover0:derives G(cover z(Succ(bound z))pool))
 (formed:derives G(row V K Context[xs])) (paid:derives G(row V K Children[z 3;z 4;z 5;xs;ds]))
 (hit:derives G(row V K Maximum[xs;q])):derives G(mem z pool q).
Proof.
 pose(t:=formed_member _ _ _ _ _ _ _ md formed hit).
 pose(qfit:=transitive _ _ _ _ (within _ _ _ _ _ 0 t) small).
 pose(bigmd:=and_left _ _ _ big).
 assert(wide:derives G(Le V(z 1))).
 { eapply transitive;[exact small|eapply transitive;[apply raw_fit,reflexive|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|exact(and_left _ _ _ (and_right _ _ _ big))]]]. }
 pose(can:=get _ _ _ _ _ cover0 (ArithmeticSuccessorDeductions.successor_monotone _ _ _ qfit)).
 eapply imp_elim;[eapply imp_elim;[exact can|exact(Rows.copy _ _ _ _ _ _ _ _ _ wide md bigmd t)]|].
 eapply ex_elim;[exact(ArgumentSelection.select_argument _ _ _ _ _ _ _ _ _ _ _ md hit paid)|].
 match goal with |-derives ?J _=>change (derives J (shift_formula(witness z q))) end. unfold shift_formula;rewrite wit_ren.
 match goal with |-derives (?P::?C) _=>pose(mv:=under_binder G P);pose(h:=here C P) end.
 pose proof(mv _ md) as m0;rewrite ArgumentSelection.model_rename in m0.
 pose proof(mv _ bigmd) as m1;rewrite ArgumentSelection.model_rename in m1.
 apply (offer _ _ _ (Var 0)).
 - exact(transitive _ _ _ _ (and_left _ _ _ h)(mv _ small)).
 - unfold obs,observes,act.
   exact(Rows.copy _ _ _ _ _ _ _ _ _ (mv _ wide) m0 m1 (and_right _ _ _ h)).
Qed.
Print Assumptions formed_member.
Print Assumptions receives.
