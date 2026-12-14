(** Decode the seven literal contextual-step clauses. Each recursive use
    receives its original Context row, including the successor depth under
    a lambda. The root alone calls the directional beta action. *)
From Stdlib Require Import List Lia.
From ObserverContextWalk Require Export Root.
From ManuscriptArithmeticTransport Require EquationView.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptRawObservation Require ProductHead.
From ManuscriptCostedContext Require Scratch.
From ObserverExpansion Require Rows.
From PTSrk.SelfConsistency Require Import ArithmeticFactTransport ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation app:=(binary TApp).
Lemma canonical G e dir n c x y x' y' a E q d p k
 (S:derives G(step e n c x y)) (I:derives G(input e true a E(incoming dir x y)q d p k))
 (L:derives G(Eq x' x))(R:derives G(Eq y' y))
 (use:derives G(Le x'(e 1))->derives G(Le y'(e 1))->derives G(input e true a E(incoming dir x' y')q d p k)->
 derives G(result e true a E(incoming dir y' x')q p k)):derives G(result e true a E(incoming dir y x)q p k).
Proof.
 assert(l:derives G(Le x'(e 1))) by (eapply left_equality;[apply symmetry;exact L|apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ 2 S)]).
 assert(r:derives G(Le y'(e 1))) by (eapply left_equality;[apply symmetry;exact R|apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ 3 S)]).
 eapply (cast_result _ _ _ _ _ (incoming dir y' x'));[destruct dir;[exact L|exact R]|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply(use l r)].
 eapply (source_term _ _ _ _ _ (incoming dir x y));[apply symmetry;destruct dir;[exact R|exact L]|exact I].
Qed.
Lemma annotation G e a E A B b q d p k (M:derives G(premises e)) (dest:derives G(Le(lam B b)(e 1)))
 (I:derives G(input e true a E(lam A b)q d p k))(cap:derives G(Le k(e 13))):
 derives G(result e true a E(lam B b)q p k).
Proof. eapply Scratch.annotation;[| | | | |exact cap|exact I].
 - take M.
 - take M.
 - take M.
 - apply copy_room,M.
 - eapply visible;[exact I|eapply transitive;[exact dest|apply step_fit]].
Qed.
Ltac shape_from row bound:=eapply locals;eapply visible;[exact row|eapply transitive;[exact bound|apply step_fit]].
Lemma lambda G e dir n c x y a E A q d p k (M:derives G(premises e)) (H:derives G(history e dir d))(S:derives G(step e n c x y))
 (B:derives G(Le (lam A(incoming dir y x))(e 1))) (I:derives G(input e true a E(lam A(incoming dir x y))q d p k))(cap:derives G(Le k(e 13))):
 derives G(result e true a E(lam A(incoming dir y x))q p k).
Proof. eapply Frames.lambda;[exact M|exact I|shape_from I B|exact cap|exact(descendant _ _ _ true _ _ _ _ _ M H S)]. Qed.
Lemma left G e dir n c x y a E u q d p k (M:derives G(premises e)) (H:derives G(history e dir d))(S:derives G(step e n c x y))
 (B:derives G(Le (app(incoming dir y x)u)(e 1))) (I:derives G(input e true a E(app(incoming dir x y)u)q d p k))(cap:derives G(Le k(e 13))):
 derives G(result e true a E(app(incoming dir y x)u)q p k).
Proof. eapply Frames.application;[exact M|exact I|shape_from I B|exact cap|exact(descendant _ _ _ true _ _ _ _ _ M H S)|apply unchanged,M]. Qed.
Lemma right G e dir n c x y a E u q d p k (M:derives G(premises e)) (H:derives G(history e dir d))(S:derives G(step e n c x y))
 (B:derives G(Le (app u(incoming dir y x))(e 1))) (I:derives G(input e true a E(app u(incoming dir x y))q d p k))(cap:derives G(Le k(e 13))):
 derives G(result e true a E(app u(incoming dir y x))q p k).
Proof. eapply Frames.application;[exact M|exact I|shape_from I B|exact cap|apply unchanged,M|exact(descendant _ _ _ false _ _ _ _ _ M H S)]. Qed.
Theorem tree G e dir (root:Root.action dir) d n c x y a E q p k (M:derives G(premises e))(H:derives G(history e dir d))
 (S:derives G(step e n c x y))(I:derives G(input e true a E(incoming dir x y)q d p k))(cap:derives G(Le k(e 13))):
 derives G(result e true a E(incoming dir y x)q p k).
Proof.
 eapply EquationView.inspect_step;[|exact S|];[exact(and_left _ _ _ M)|].
 intros op inc;destruct op;cbn in inc;try solve[exfalso;intuition discriminate];
 try match goal with t:EquationProgram.parent|-_=>destruct t end.
 all:intros J f v move F ch raw;goal_result;carry move M;carry move S;carry move I;carry move H;carry move cap;
 eapply canonical;[exact S|exact I|exact(F 2)|exact(F 3)|];cbn [EquationProgram.fields EquationProgram.parent_tag nth];intros l r src.
 - eapply Root.beta;[exact root|exact M|exact(raw 3 _ _ eq_refl)|exact l|exact r|exact src|exact cap].
 - destruct dir; (apply false_elim;eapply ProductHead.no_tree;[|exact(and_left _ _ _ src)];take M).
 - destruct dir;eapply annotation;[exact M|exact l|exact src|exact cap|exact M|exact r|exact src|exact cap].
 - destruct dir;[eapply(left _ _ true)|eapply(left _ _ false)];first[exact M|exact H|exact(ch 0 _ _ eq_refl)|exact l|exact r|exact src|exact cap].
 - destruct dir; (apply false_elim;eapply ProductHead.no_tree;[|exact(and_left _ _ _ src)];take M).
 - destruct dir;[eapply(lambda _ _ true)|eapply(lambda _ _ false)];first[exact M|exact H|exact(ch 0 _ _ eq_refl)|exact l|exact r|exact src|exact cap].
 - destruct dir;[eapply(right _ _ true)|eapply(right _ _ false)];first[exact M|exact H|exact(ch 0 _ _ eq_refl)|exact l|exact r|exact src|exact cap].
Qed.
Print Assumptions tree.
