(** The result mass is determined by the token, even when the formation
    row and the measured-witness row live in different finite cost tables. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import MassView.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticDigitSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Definition agrees U K tag q p:=BAll U (Imp (ask (sh K) (sh U) (fm tag (sh q) (Var 0))) (Eq (sh p) (Var 0))).
Lemma agrees_sub U K tag q p s:subst_formula s (agrees U K tag q p)=agrees (subst_term s U) (subst_term s K) tag (subst_term s q) (subst_term s p).
Proof. unfold agrees,BAll,ask,fm;cbn [subst_formula fst snd];rewrite fact_subst;cbn [map subst_term lift_subst];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma agrees_ren U K tag q p f:rename_formula f (agrees U K tag q p)=agrees (rn f U) (rn f K) tag (rn f q) (rn f p).
Proof. unfold agrees,BAll,ask,fm;cbn [rename_formula fst snd];rewrite fact_rename;cbn [map rename_term lift_rename];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma use_agrees G U K tag q p v (a:derives G (agrees U K tag q p)) (row:derives G (ask K U (fm tag q v))):derives G (Eq p v).
Proof. pose proof (all_elim _ _ v a) as h;unfold inst in h;cbn [subst_formula] in h;unfold ask,fm in h;cbn [fst snd] in h;rewrite fact_subst in h;
 cbn [map subst_term replace_zero] in h;rewrite !instantiate_shift_term in h.
 exact (imp_elim _ _ _ (imp_elim _ _ _ h (within _ _ _ _ _ 1 row)) row). Qed.
Lemma establish G U K tag q p
 (go:forall J f z,mv G J f->derives J (ask (rn f K) (rn f U) (fm tag (rn f q) z))->derives J (Eq (rn f p) z)):derives G (agrees U K tag q p).
Proof. apply all_intro,imp_intro,imp_intro;apply (go _ S (Var 0));[intros Z h;apply under,under;exact (renaming _ _ S h)|apply here]. Qed.
Lemma leaf G U K tag (m:derives G (CostProgram.model U K)):derives G (agrees U K tag (bottom tag) (floor tag)).
Proof. apply establish;intros J f z push row;pose proof (push _ m) as m';rewrite CostProgram.model_ren in m'.
 destruct tag;exact (leaf_mass _ _ _ _ _ m' row). Qed.
Lemma pair G U K tag x y v w (m:derives G (CostProgram.model U K)) (l:derives G (agrees U K (negb tag) x v)) (r:derives G (agrees U K tag y w)):
 derives G (agrees U K tag (pair_term x y) (joined tag v w)).
Proof.
 apply establish;intros J f z push row;rewrite ArithmeticCallSyntax.pair_rename in row.
 pose proof (push _ m) as md;rewrite CostProgram.model_ren in md.
 eapply (mass_pair _ _ _ tag);[exact md|exact row|];intros JJ g a b push2 L R EQ.
 pose proof (push _ l) as L0;rewrite agrees_ren in L0;pose proof (push2 _ L0) as L1;rewrite agrees_ren in L1.
 pose proof (push _ r) as R0;rewrite agrees_ren in R0;pose proof (push2 _ R0) as R1;rewrite agrees_ren in R1.
 pose (eqx:=use_agrees _ _ _ _ _ _ _ L1 L). pose (eqy:=use_agrees _ _ _ _ _ _ _ R1 R).
 eapply ArithmeticEquality.transitivity;[|exact EQ];destruct tag;cbn [joined mass_arrow rename_term rename_formula];try apply successor;apply addition;assumption.
Qed.
Definition authority:=CostProgram.model (Var 4) (Var 5).
Definition ft tag:=agrees (Var 6) (Var 7) tag (Var 0) (Var 1).
Definition wt_mass tag:=agrees (Var 8) (Var 9) tag (Var 0) (Var 2).
Lemma form_at G e tag q p (h:derives G (result ft tag e [q;p])):derives G (agrees (e 4) (e 5) tag q p).
Proof. unfold result,ft in h;rewrite agrees_sub in h;exact h. Qed.
Lemma weight_at G e tag q d p k (h:derives G (result wt_mass tag e [q;d;p;k])):derives G (agrees (e 4) (e 5) tag q p).
Proof. unfold result,wt_mass in h;rewrite agrees_sub in h;exact h. Qed.
Ltac strict:=first [apply ArithmeticPairDeductions.left_bound|apply ArithmeticPairDeductions.right_bound|
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound];
 first[apply ArithmeticPairDeductions.left_bound|apply ArithmeticPairDeductions.right_bound]].
Ltac child_mass G e I C idx tag:=
 let row:=constr:(C idx _ _ eq_refl) in lazymatch type of row with derives _ (fact _ _ _ ?ys)=>
 exact (form_at _ _ _ _ _ (here_prior G false true ft e _ tag ys I eq_refl ltac:(strict) row)) end.
Lemma formation:cases false true authority ft.
Proof.
 intros t i h;destruct t,i;cbn [group In] in h;try solve [exfalso;intuition discriminate];intros G e M C _ I;
 unfold result,ft;rewrite agrees_sub;unfold authority in M;rewrite Payment.model_sub in M.
 - apply (leaf _ _ _ true M).
 - apply (pair _ _ _ true);[exact M|child_mass G e I C 0 false|child_mass G e I C 1 true].
 - apply (leaf _ _ _ false M).
 - apply (pair _ _ _ false);[exact M|child_mass G e I C 0 true|child_mass G e I C 1 false].
Qed.
Definition params U K T H i:=nth i [U;K;Zero;Zero;T;H] Zero.
Lemma form G U K T H tag q p (M:derives G (CostProgram.model U K)) (N:derives G (CostProgram.model T H)) (F:derives G (ask K U (fm tag q p))):
 derives G (agrees T H tag q p).
Proof.
 pose (e:=params U K T H). apply (form_at G e tag q p).
 eapply RowInduction.run;[intro b;apply bounded_all,bounded_imp;[apply fact_bounded|constructor]|exact formation|reflexivity|exact M|unfold authority;rewrite Payment.model_sub;exact N|exact F].
Qed.
Ltac subweight G e I C idx tag:=let row:=constr:(C idx _ _ eq_refl) in
 lazymatch type of row with derives _ (fact _ _ _ ?ys)=>
 exact (weight_at _ _ _ _ _ _ _ (here_prior G false false wt_mass e _ tag ys I eq_refl ltac:(strict) row)) end.
Lemma weights:cases false false (And (globals false Var) authority) wt_mass.
Proof.
 intros t i h;destruct t,i;cbn [group In] in h;try solve [exfalso;intuition discriminate];intros G e M C _ I;
 cbn [subst_formula] in M;rewrite CostBounds.global_sub in M;pose proof (and_left _ _ _ M) as U;
 pose proof (and_right _ _ _ M) as N;unfold authority in N;rewrite Payment.model_sub in N;
 unfold result,wt_mass;rewrite agrees_sub.
 - exact (leaf _ _ _ true N).
 - exact (form _ _ _ _ _ true _ _ U N (C 0 _ _ eq_refl)).
 - apply (pair _ _ _ true);[exact N|exact (form _ _ _ _ _ false _ _ U N (C 0 _ _ eq_refl))|subweight G e I C 1 true].
 - exact (form _ _ _ _ _ true _ _ U N (C 0 _ _ eq_refl)).
 - exact (leaf _ _ _ false N).
 - apply (pair _ _ _ false);[exact N|subweight G e I C 0 true|subweight G e I C 1 false].
Qed.
Theorem weight G U K T H tag q d p k z (M:derives G (CostProgram.model U K)) (N:derives G (CostProgram.model T H))
 (W:derives G (ask K U (wt tag q d p k))) (F:derives G (ask H T (fm tag q z))):derives G (Eq p z).
Proof.
 eapply use_agrees;[|exact F]. pose (e:=params U K T H);apply (weight_at G e tag q d p k).
 eapply RowInduction.run;[intro b;apply bounded_all,bounded_imp;[apply fact_bounded|constructor]|exact weights|reflexivity|exact M| |exact W].
 cbn [subst_formula];rewrite CostBounds.global_sub;unfold authority;rewrite Payment.model_sub;apply and_intro;assumption.
Qed.
Print Assumptions form.
Print Assumptions weight.
