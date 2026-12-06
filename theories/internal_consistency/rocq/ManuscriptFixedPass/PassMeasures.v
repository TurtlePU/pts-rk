(** Uniform mass and sort support for either endpoint of every original
    accepted degree-pass row. The cost exponent is the measured input node count. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticEquality ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticTermNodesCodeBound ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows Workspace.
From ManuscriptFixedPass Require Export MeasureParents.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Lemma branches G e root tag k a i (op:operation k=Tree)(M:derives G(setup e))(H:derives G(history e root))
 (head:derives G(Eq(nth 1(project a k)Zero)root))(mass:derives G(Le i(e 1)))
 (fit:derives G(Le(pair_field tag 3(project a k))(e 1)))
 (P:outcome_rows G(e 2)(Succ(e 1))(inner k a))
 (I:derives G(initial(tail e)(pair_field tag 1(project a k))i)):
 derives G(result(tail e)(pair_field tag 3(project a k))i).
Proof.
 destruct k;try discriminate;cbn [project pass_args pair_field nth] in *.
 - apply retained,I.
 - apply retained,I.
 - eapply MeasureParents.binder;[exact M|exact H| |exact mass|exact fit|exact(P 0 _ _ eq_refl)|exact I].
   eapply right_equality;[exact head|apply ArithmeticBinaryConstructors.second_bound].
 - eapply MeasureParents.application;[exact M|exact H| | |exact mass|exact(P 0 _ _ eq_refl)|exact(P 1 _ _ eq_refl)|exact(P 2 _ _ eq_refl)|exact I];
   eapply right_equality;[exact head|apply ArithmeticBinaryConstructors.first_bound|exact head|apply ArithmeticBinaryConstructors.second_bound].
Qed.
Lemma advance:steps.
Proof.
 intros G e s tag d h x y c i M H P I.
 assert(mass:derives G(Le i(e 1))).
 { eapply transitive;[eapply ArithmeticTermNodesCodeBound.bound;[part (and_left _ _ _ M)|exact(and_left _ _ _ I)]|].
   destruct tag;[exact(field _ _ _ _ _ 1 P)|exact(field _ _ _ _ _ 2 P)]. }
 assert(fit:derives G(Le(choose tag x y)(e 1)))by(destruct tag;[exact(field _ _ _ _ _ 3 P)|exact(field _ _ _ _ _ 4 P)]).
 eapply(inspect _ (e 1)(e 3)(e 4)(e 2) Tree _ _ ltac:(part (and_left _ _ _ M)) P).
 intros k ok op J f a m eq guard inner_rows ext.
 assert(E:forall z,derives J(Eq(pair_field tag z(project a k))(rn f(pair_field tag z(pass_args d s h x y c))))).
 { intro z;unfold pair_field;rewrite choose_ren;apply choice_eq;apply eq. }
 pose proof(m _ M)as mm;rewrite setup_ren in mm.
 pose proof(m _ H)as hh;rewrite history_ren in hh.
 pose proof(m _ I)as ii;rewrite initial_ren in ii.
 rewrite result_ren;eapply result_copy;[exact(E 3)|].
 eapply (branches J (map_env f e) (rn f s) tag k a (rn f i));[exact op|exact mm|exact hh|exact(eq 1)|exact(m _ mass)| |exact inner_rows|].
 - eapply left_equality;[apply symmetry;exact(E 3)|exact(m _ fit)].
 - eapply initial_copy;[apply symmetry;exact(E 1)|exact ii].
Qed.
Definition environment (p:env) j:=match j with 0=>Add(p 0)(p 4)|S k=>p k end.
Theorem measured G p tag d s h x y c i (M:derives G(models p))
 (P:derives G(pass(p 0)(p 1)d s h x y c))(I:derives G(initial p(choose tag s h)i)):
 derives G(result p(choose tag x y)i).
Proof.
 apply (fold advance G(environment p)tag d s h x y c i);[|exact P|exact I].
 apply and_intro;[exact M|apply and_intro;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]].
Qed.
Print Assumptions measured.
