(** Original formation rows yield cost rows at the identical token or domain. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Export Construct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Definition regs (xs:list term):env:=fun i=>nth i xs Zero.
Lemma mass_sub V K b q f:subst_formula f(mass V K b q)=mass(subst_term f V)(subst_term f K)b(subst_term f q).
Proof. unfold mass;rewrite witness_sub;reflexivity. Qed.
Lemma mass_ren V K b q f:rename_formula f(mass V K b q)=mass(rn f V)(rn f K)b(rn f q).
Proof. unfold mass;rewrite witness_ren;reflexivity. Qed.
Lemma weight_sub V K b q d p f:subst_formula f(weight V K b q d p)=weight(subst_term f V)(subst_term f K)b(subst_term f q)(subst_term f d)(subst_term f p).
Proof. unfold weight;rewrite witness_sub;reflexivity. Qed.
Lemma weight_ren V K b q d p f:rename_formula f(weight V K b q d p)=weight(rn f V)(rn f K)b(rn f q)(rn f d)(rn f p).
Proof. unfold weight;rewrite witness_ren;reflexivity. Qed.
Lemma move_model G J f V K (move:mv G J f)(M:derives G(assume V K)):derives J(assume(rn f V)(rn f K)).
Proof. pose proof(move _ M) as H;unfold assume in H;rewrite model_ren in H;exact H. Qed.
Lemma packet G V K b q p k a (head:output k a=fm b q p)(Q:raw_fit G V q)
 (M:derives G(assume V K))(C:facts G(width V)K(children k a)):derives G(mass V K b q).
Proof. pose proof(form_row _ _ _ _ _ _ _ _ head Q M C) as R;eapply pack_mass;[exact Q|eapply mass_bounds;[exact M|exact R]|exact R]. Qed.
Definition joined b x y:=if b:bool then mass_arrow x y else Add x y.
Lemma pair_mass G V K b x y (M:derives G(assume V K))(Q:raw_fit G V(pair_term x y))
 (X:derives G(mass V K(negb b)x))(Y:derives G(mass V K b y)):derives G(mass V K b(pair_term x y)).
Proof.
 eapply(open_two _ _ _ _ _ _ _ _ _ _ X Y);intros J f u v move L R;rewrite mass_ren.
 pose (a:=regs[rn f x;rn f y;u;v]).
 destruct b;[eapply(packet _ _ _ true (pair_term (rn f x)(rn f y)) (mass_arrow u v) arrow a eq_refl)|eapply(packet _ _ _ false (pair_term (rn f x)(rn f y)) (Add u v) cons a eq_refl)];
 first[exact(move _ Q)|exact(move_model _ _ _ _ _ move M)|exact(L,(R,tt))].
Qed.
Definition form_target b:=mass(Var 1)(Var 5)b(Var 0).
Definition cost_assumption:=assume(Var 0)(Var 4).
Lemma assume_at e:subst_formula e cost_assumption=assume(e 0)(e 4).
Proof. unfold cost_assumption,assume;rewrite model_sub;reflexivity. Qed.
Lemma form_at e b q:result form_target b e [q]=mass(e 0)(e 4)b q.
Proof. unfold result,form_target;rewrite mass_sub;reflexivity. Qed.
Lemma source_forms:cases true true cost_assumption form_target.
Proof.
 intros t k inc;destruct t,k;cbn [group In] in inc;try solve [exfalso;intuition discriminate];intros G e M C P I;
 cbn [head_at source_head snd];rewrite form_at;rewrite assume_at in M.
 - exact(packet _ _ _ true (atom NZero)(Succ Zero) ground Var eq_refl (within _ _ _ _ _ 0 P) M tt).
 - apply pair_mass;[exact M|exact(within _ _ _ _ _ 0 P)| |].
   + rewrite <-form_at; eapply(here_prior _ _ _ _ _ _ false [Var 0] I eq_refl (ArithmeticPairDeductions.left_bound _ _ _) (C 0 _ _ eq_refl)).
   + rewrite <-form_at; eapply(here_prior _ _ _ _ _ _ true [Var 1] I eq_refl (ArithmeticPairDeductions.right_bound _ _ _) (C 1 _ _ eq_refl)).
 - exact(packet _ _ _ false (atom GEmpty) Zero empty Var eq_refl (within _ _ _ _ _ 0 P) M tt).
 - apply pair_mass;[exact M|exact(within _ _ _ _ _ 0 P)| |].
   + rewrite <-form_at;eapply(here_prior _ _ _ _ _ _ true [Var 0] I eq_refl (ArithmeticPairDeductions.left_bound _ _ _) (C 0 _ _ eq_refl)).
   + rewrite <-form_at;eapply(here_prior _ _ _ _ _ _ false [Var 1] I eq_refl (ArithmeticPairDeductions.right_bound _ _ _) (C 1 _ _ eq_refl)).
Qed.
Definition parameters V H R m K:=regs[V;H;R;m;K].
Lemma witness_small V K B o xs:bounded(witness V K B o xs).
Proof. apply bounded_ex,fact_bounded. Qed.
Theorem original_mass G V R m H K b q (S:derives G(ObservationProgram.model V R m H))
 (M:derives G(assume V K))(P:derives G(fact H(Succ V)(op true b)[q])):derives G(mass V K b q).
Proof. change (derives G(mass(parameters V H R m K 0)(parameters V H R m K 4)b q));rewrite <-form_at.
 eapply(RowInduction.run true true cost_assumption form_target);[intro;apply witness_small|apply source_forms|reflexivity|exact S|rewrite assume_at;exact M|exact P].
Qed.
Print Assumptions original_mass.
