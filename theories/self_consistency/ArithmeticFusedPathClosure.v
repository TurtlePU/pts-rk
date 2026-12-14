(** Finite reachability for a bounded object-language closure condition.
    Variable zero of C denotes a candidate set of vertices. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaSubstitution ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticClauseRenaming ArithmeticSuccessorDeductions
 ArithmeticFiniteComprehension ArithmeticFiniteSets ArithmeticFiniteSetActions ArithmeticBoundedDigits ArithmeticFusedScopedPaths
 ArithmeticFusedInsertionPaths ArithmeticFusedFutureGuardedWorld.
Module ArithmeticFusedPathClosure.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSets.ArithmeticFiniteSets
 ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.

Definition choices l:=capacity (Succ l).
Definition link l C x y:=BAll (choices l) (Imp C
 (Imp (member (Var 0) (shift_term x)) (member (Var 0) (shift_term y)))).
Definition path l C x y:=And (Le x l) (And (Le y l) (link l C x y)).

Lemma link_ren l C x y f:rename_formula f (link l C x y)=
 link (rn f l) (rename_formula (lift_rename f) C) (rn f x) (rn f y).
Proof. unfold link,BAll;cbn [rename_formula rename_term lift_rename];
 rewrite !member_rename,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma path_ren l C x y f:rename_formula f (path l C x y)=
 path (rn f l) (rename_formula (lift_rename f) C) (rn f x) (rn f y).
Proof. unfold path;cbn [rename_formula];rewrite link_ren;reflexivity. Qed.
Lemma link_sub l C x y f:subst_formula f (link l C x y)=
 link (sb f l) (subst_formula (lift_subst f) C) (sb f x) (sb f y).
Proof. unfold link,BAll;cbn [subst_formula subst_term lift_subst];
 rewrite !member_subst,!ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma path_sub l C x y f:subst_formula f (path l C x y)=
 path (sb f l) (subst_formula (lift_subst f) C) (sb f x) (sb f y).
Proof. unfold path;cbn [subst_formula];rewrite link_sub;reflexivity. Qed.
Lemma path_bounded l C x y (b:bounded C):bounded (path l C x y).
Proof. unfold path,link;repeat first [exact b|apply bounded_and|apply bounded_all|apply bounded_imp|
 apply ArithmeticBoundedDigits.digit_bounded|apply bounded_le]. Qed.

Definition move (G J:list formula) (f:nat->nat):=
 forall F,derives G F->derives J (rename_formula f F).

Definition use_link G l C x y U (p:derives G (link l C x y))
 (fit:derives G (Le U (choices l))) (closed:derives G (inst U C))
 (hx:derives G (member U x)):derives G (member U y).
Proof.
 pose proof (all_elim G _ U p) as take.
 unfold inst in take;cbn [subst_formula subst_term replace_zero] in take.
 rewrite !member_subst,!ArithmeticEquality.instantiate_shift_term in take.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ take fit) closed) hx).
Defined.

Definition edge G l C x y (bx:derives G (Le x l)) (by':derives G (Le y l))
 (step:forall J f,move G J f->forall U,derives J (Le U (choices (rn f l)))->
   derives J (inst U (rename_formula (lift_rename f) C))->
   derives J (member U (rn f x))->derives J (member U (rn f y))):
 derives G (path l C x y).
Proof.
 apply and_intro;[exact bx|apply and_intro;[exact by'|]].
 apply all_intro,imp_intro,imp_intro,imp_intro.
 eapply (step _ S _ (Var 0));[apply under,under,here|
 rewrite ArithmeticFormulaSubstitution.instantiate_lift_shift;apply under,here|apply here].
 Unshelve. intros F h;apply under,under,under;exact (renaming _ _ S h).
Defined.

Definition identity G l C x (bx:derives G (Le x l)):derives G (path l C x x).
Proof. apply and_intro;[exact bx|apply and_intro;[exact bx|apply all_intro,imp_intro,imp_intro,imp_intro,here]]. Defined.
Definition compose G l C x y z (p:derives G (path l C x y)) (q:derives G (path l C y z)):
 derives G (path l C x z).
Proof.
 eapply edge;[exact (and_left _ _ _ p)|exact (and_left _ _ _ (and_right _ _ _ q))|].
 intros J f mv U fit closed inside.
 pose proof (mv _ (and_right _ _ _ (and_right _ _ _ p))) as first;rewrite link_ren in first.
 pose proof (mv _ (and_right _ _ _ (and_right _ _ _ q))) as second;rewrite link_ren in second.
 eapply use_link;[exact second|exact fit|exact closed|eapply use_link;eassumption].
Defined.

(** Every closed set for the larger edge relation is closed for the
    smaller relation. Such an inclusion forgets an edge refinement. *)
Definition weaken G l C D x y (p:derives G (path l C x y))
 (closed:forall J f,move G J f->forall U,derives J (Le U (choices (rn f l)))->
   derives J (inst U (rename_formula (lift_rename f) D))->
   derives J (inst U (rename_formula (lift_rename f) C))):
 derives G (path l D x y).
Proof.
 eapply edge;[exact (and_left _ _ _ p)|exact (and_left _ _ _ (and_right _ _ _ p))|].
 intros J f mv U fit h inside.
 pose proof (mv _ (and_right _ _ _ (and_right _ _ _ p))) as link0;rewrite link_ren in link0.
 exact (use_link _ _ _ _ _ _ link0 fit (closed J f mv U fit h) inside).
Defined.

Definition induction G l C x y A (b:bounded A) (p:derives G (path l C x y))
 (hx:derives G (inst x A))
 (step:forall J f,move G J f->forall U,
   derives J (realizes (rename_formula (lift_rename f) A) U (Succ (rn f l)))->
   derives J (inst U (rename_formula (lift_rename f) C))):derives G (inst y A).
Proof.
 pose proof (renaming _ _ S p) as hp;rewrite path_ren in hp.
 pose proof (renaming _ _ S hx) as h0;rewrite ArithmeticClauseRenaming.renamed_instance in h0.
 eapply ex_elim;[exact (separation G A (Succ l) b)|].
 unfold shift_formula;rewrite ArithmeticClauseRenaming.renamed_instance.
 match goal with |- derives (?h::?J) _=>pose proof (and_right _ _ _ (here J h)) as table end.
 eapply forward;[eapply use_member;[exact table|apply ArithmeticSuccessorDeductions.successor_monotone,under;exact (and_left _ _ _ (and_right _ _ _ hp))]|].
 eapply use_link;[apply under;exact (and_right _ _ _ (and_right _ _ _ hp))|eapply and_left;apply here|eapply (step _ S _ (Var 0));exact table|].
 eapply backward;[eapply use_member;[exact table|apply ArithmeticSuccessorDeductions.successor_monotone,under;exact (and_left _ _ _ hp)]|apply under;exact h0].
 Unshelve. intros F h;apply under;exact (renaming _ _ S h).
Defined.

Definition scoped P:=ArithmeticFusedScopedPaths.closed (ArithmeticFusedFutureGuardedWorld.up0 1 P) (Var 0).
Lemma scoped_path P x y:path (ArithmeticFusedInsertionPaths.limit P) (scoped P) x y =
 ArithmeticFusedScopedPaths.path P x y.
Proof. reflexivity. Qed.
End ArithmeticFusedPathClosure.
Print Assumptions ArithmeticFusedPathClosure.weaken.
Print Assumptions ArithmeticFusedPathClosure.induction.
