(** Ground checks are deductions in R itself. Even at an internally selected
    nonstandard boundary, every standard raw code gets its intended rank. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Capacity Selector Standard GroundLogic.
From UniformTest Require Order.
From UniformReadback Require Boundary.
From UniformEmpty Require Carrier.
From HierarchyTest Require Graphs Language Names Numerals Readback.
Import ListNotations FirstOrder FunctionalSyntax.
Local Notation "'num' x" := (numeral x) (at level 10).
Local Abbreviation rank := Readback.rank.
Local Abbreviation mp d h := (implication_elim _ _ _ _ d h).
Local Abbreviation rhs d := (conjunction_right _ _ _ _ d).
Local Abbreviation lhs d := (conjunction_left _ _ _ _ d).

Lemma finite_domain {n} G (g b:term n) x
 (stop:derives G(Selector.boundary g)) (size:derives G(Selector.level g b)):
 derives G(Carrier.domain (Carrier.segment b) (num x)).
Proof.
 assert (above:derives G(neg(less_equal b (num x)))).
 { apply implication_intro. eapply bound_cases;[apply here_rule|intros j jx].
   pose (D:=equal b(num j)::less_equal b(num x)::G).
   assert (gj:derives D(less_equal g(num j))).
   { exact (GroundLogic.replace_name D (Uniform.Language.set Uniform.Language.empty 1 g) 0
       (Uniform.Language.Le (Uniform.Language.V 1)(Uniform.Language.V 0)) b (num j)
       (here_rule _ _) (under _ _ _ (under _ _ _ (Capacity.height_fit _ _ _ size)))). }
   eapply (bound_cases D j g);[exact gj|intros i ij].
   eapply implication_elim;[exact (above_bound _ (S x) i ltac:(lia))|].
   eapply (GroundLogic.replace_name _ (Uniform.Language.set Uniform.Language.empty 1 (num(S x))) 0
     (Uniform.Language.Le (Uniform.Language.V 1)(Uniform.Language.V 0)) g (num i)).
   - apply here_rule.
   - apply under,under,under;exact (Boundary.above_standard _ _ x stop). }
 apply conjunction_intro.
 - eapply disjunction_elim;[apply Standard.compare_at| |apply here_rule].
   apply source_ex_falso;exact(mp (under _ _ _ above) (here_rule _ _)).
 - apply implication_intro;eapply implication_elim;[exact(under _ _ _ above)|].
   eapply (GroundLogic.replace_name _ (Uniform.Language.set Uniform.Language.empty 1 (num x)) 0
     (Uniform.Language.Le (Uniform.Language.V 0)(Uniform.Language.V 1)) (num x) b).
   + apply here_rule.
   + apply numeral_order;lia.
Qed.
Theorem finite_ranks {n} G (g b:term n) x
 (stop:derives G(Selector.boundary g)) (size:derives G(Selector.level g b)):
 derives G(Graphs.admitted (Carrier.segment b) (num x) (num(rank x))).
Proof. apply Numerals.admitted;apply finite_domain with g;assumption. Qed.

Definition name x := Names.Name (Language.L.N x) (Language.L.N(rank x)) (Language.L.N 0).
Local Abbreviation closed p := (Language.read Carrier.cut (@Language.L.empty 0) p).
Theorem term_names x : derives [] (closed (Names.valid(name x))).
Proof. apply conjunction_intro;[apply Numerals.admitted;apply Standard.all_standard|apply Standard.all_standard]. Qed.
Theorem membership_changes :
 derives [] (closed (Names.named_edge (name 0) (Names.application (name 2)))) /\
 derives [] (neg (closed (Names.named_equal (name 2) (Names.application (name 2))))).
Proof.
 pose proof (proj1 Readback.distinguishes) as two.
 assert (zero_rank:rank 0=0) by reflexivity.
 split.
 - apply conjunction_intro.
   + change (@derives 0 [] (Graphs.member (num(rank 0))(num(rank 0))(num(rank 2))(num(rank 2)))).
     rewrite zero_rank,two. apply conjunction_intro;
       [apply Order.named_member with 0;[apply equality_refl|lia]|apply disjunction_left,equality_refl].
   + apply disjunction_left;exact (theory _ _ _ (ax_neq 1 0 ltac:(lia))).
 - apply implication_intro.
   pose proof (rhs (here_rule [] (closed (Names.named_equal (name 2) (Names.application (name 2)))))) as read.
   pose proof (mp (lhs read) (equality_refl _ _ zero)) as one.
   pose proof (mp (rhs one) (theory _ _ _ (ax_neq 1 0 ltac:(lia)))) as eq.
   change (@derives 0 [closed (Names.named_equal (name 2) (Names.application (name 2)))] (equal (num 2)(num(rank 2)))) in eq.
   rewrite two in eq;exact(mp (theory _ _ _ (ax_neq 2 3 ltac:(lia))) eq).
Qed.
Print Assumptions finite_ranks.
Print Assumptions term_names.
Print Assumptions membership_changes.
