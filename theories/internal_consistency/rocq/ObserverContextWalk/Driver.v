(** Bounded simultaneous induction over the old physical Tree/Children
    witness. The contextual proof code, both endpoints, environment, token,
    mass and price are universally varied at each smaller witness. *)
From Stdlib Require Import List.
From ObserverContextWalk Require Export Sites Banks.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticAdditionCancellation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Lemma target_fits G e dir n c x y (S:derives G(step e n c x y)):derives G(Le(incoming dir y x)(external e)).
Proof. eapply transitive;[|apply step_fit];destruct dir;apply ArithmeticDiscreteOrder.reflects;first[exact(field_bound _ _ _ _ _ 2 S)|exact(field_bound _ _ _ _ _ 3 S)]. Qed.
Lemma layer dir (root:Root.action dir) G e d b (M:derives G(subst_formula e(premises Var)))(H:derives G(history e dir d)):
 derives G(instance 9(schema dir)b e d Var).
Proof. rewrite premises_sub in M;rewrite matrix;unfold task;do 3 apply imp_intro.
 match goal with |-derives (?cap::?row::?edge::?ctx) _=>
 pose (m:=under _ cap _ (under _ row _ (under _ edge _ M)));pose (ih:=under _ cap _ (under _ row _ (under _ edge _ H)));
 pose (S:=under _ cap _ (under _ row _ (here ctx edge)));pose(I:=under _ cap _ (here (edge::ctx) row));pose (bound:=here (row::edge::ctx) cap) end.
 destruct b.
 - eapply Sites.tree;[exact root|exact m|exact ih|exact S|exact I|exact bound].
 - eapply Banks.transform;[exact m|exact I|eapply visible;[exact I|eapply target_fits;exact S]|exact bound|eapply descendant;[exact m|exact ih|exact S]|eapply descendant;[exact m|exact ih|exact S]].
Qed.
Theorem all_witnesses dir (root:Root.action dir) G e (M:derives G(premises e)):
 derives G(All(prop(both 9(schema dir))e)).
Proof. eapply(BoundedWalk.all 9(schema dir)(premises Var)(small dir)(layer dir root));rewrite premises_sub;exact M. Qed.
Theorem run G e b dir (root:Root.action dir) d n c x y a E q p k (M:derives G(premises e)) (S:derives G(step e n c x y))
 (I:derives G(input e b a E(incoming dir x y)q d p k))(cap:derives G(Le k(e 13))):
 derives G(result e b a E(incoming dir y x)q p k).
Proof. pose proof(all_elim _ _ d (all_witnesses dir root G e M)) as H;rewrite prop_inst in H.
 pose(v:=fun i=>nth i[n;c;x;y;a;E;q;p;k]Zero).
 pose proof(BoundedWalk.read _ 9(schema dir)b e d v H (arguments _ _ b dir _ _ _ _ _ _ _ _ _ _ ltac:(take M) S I)) as row.
 rewrite matrix in row;exact(imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ row S) I)cap).
Qed.
Print Assumptions all_witnesses.
Print Assumptions run.
