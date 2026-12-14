(** A common polynomial ceiling for all cost calls at a private observer
    width. The table capacity is taken only after choosing this ceiling. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Export CostBounds.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution ArithmeticStructuralCallBounds ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Definition registers V:=upper (Succ V) V.
Definition width V:=pair_term (numeral 32) (tuple_term(repeat(registers V)4)).
Definition raw_fit G V x:=derives G(Le x V).
Lemma reg G V:derives G(Le(Succ V)(registers V)).
Proof. apply scale_leaf. Qed.
Lemma price G V p d (P:raw_fit G(Succ V)p)(D:raw_fit G V d):raw_fit G(registers V)(upper p d).
Proof. apply ArithmeticProductComparison.monotone;[apply ArithmeticAdditionOrder.monotone;[exact P|]|];
 apply ArithmeticSuccessorDeductions.successor_monotone,D. Qed.
Lemma tuple_room G B xs n (N:length xs<=n)(fields:forall x,In x xs->raw_fit G B x):
 raw_fit G(tuple_term(repeat B n))(tuple_term xs).
Proof. revert xs N fields;induction n;intros [|x xs] N F;try (cbn in N;lia);[apply reflexive|apply zero|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply F;left;reflexivity|apply IHn;[cbn in N;lia|intros;apply F;right;assumption]].
Qed.
Lemma room G V o xs (N:length xs<=4)(fields:forall x,In x xs->raw_fit G(registers V)x):
 raw_fit G(width V)(invoke o xs).
Proof. apply ArithmeticStructuralCallBounds.pair_monotone;[apply ArithmeticNumeralDeductions.order;destruct o;cbn;lia|apply tuple_room;assumption]. Qed.
Lemma width_reg G V:raw_fit G(width V)(registers V).
Proof. eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|
 apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]. Qed.
Lemma within G V H o xs i (P:derives G(fact H(Succ V)o xs)):raw_fit G V (nth i xs Zero).
Proof. exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ i P)). Qed.
Definition assume V K:=CostProgram.model(width V)K.
Lemma model_sub V K f:subst_formula f(CostProgram.model V K)=CostProgram.model(subst_term f V)(subst_term f K).
Proof. unfold CostProgram.model;rewrite ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity. Qed.
Definition witness V K B o xs:=BEx B (fact (sh K)(Succ(sh V))o(map sh xs++[Var 0])).
Lemma witness_sub V K B o xs f:subst_formula f(witness V K B o xs)=
 witness(subst_term f V)(subst_term f K)(subst_term f B)o(map(subst_term f)xs).
Proof. assert (E:map (subst_term(lift_subst f))(map sh xs)=map sh(map(subst_term f)xs)).
 { rewrite !map_map;apply map_ext;intro x;apply ArithmeticDigitSubstitution.lift_shift. }
 unfold witness,BEx;cbn [subst_formula];rewrite fact_subst,map_app,E;cbn [map subst_term lift_subst];
 rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma witness_ren V K B o xs f:rename_formula f(witness V K B o xs)=
 witness(rn f V)(rn f K)(rn f B)o(map(rn f)xs).
Proof. assert (E:map(rn(lift_rename f))(map sh xs)=map sh(map(rn f)xs)).
 { rewrite !map_map;apply map_ext;intro x;apply ArithmeticFormulaActions.rename_shift. }
 unfold witness,BEx;cbn [rename_formula];rewrite fact_rename,map_app,E;cbn [map rename_term lift_rename];
 rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma give G V K B o xs k (fit:raw_fit G B k)(P:derives G(fact K(Succ V)o(xs++[k]))):
 derives G(witness V K B o xs).
Proof. eapply(ex_intro _ _ k);unfold inst;cbn [subst_formula];rewrite fact_subst;cbn [subst_term replace_zero];
 rewrite !instantiate_shift_term,map_app,map_map;replace (map (fun x=>subst_term(replace_zero k)(sh x)) xs) with xs;
 [apply and_intro;assumption|rewrite <-(map_id xs) at 1;apply map_ext;intro x;symmetry;apply instantiate_shift_term]. Qed.
Lemma open_row G V K B o xs Z (D:derives G(witness V K B o xs))
 (use:forall J f k,mv G J f->raw_fit J(rn f B)k->
 derives J(fact(rn f K)(Succ(rn f V))o(map(rn f)xs++[k]))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact D|];apply(use _ S(Var 0));[intros A F;apply under,renaming,F|exact(and_left _ _ _ (here _ _))|exact(and_right _ _ _ (here _ _))]. Qed.
Definition mass V K b q:=witness (width V) K (Succ V) (op true b) [q].
Definition weight V K b q d p:=witness(width V) K(registers V)(op false b)[q;d;p].
Lemma pack_mass G V K b q p (qfit:raw_fit G V q)(B:derives G(formed b q p))
 (row:derives G(ask K(width V)(fm b q p))):derives G(mass V K b q).
Proof. eapply give;[eapply transitive;[exact(and_left _ _ _(and_right _ _ _ B))|apply ArithmeticSuccessorDeductions.successor_monotone,qfit]|exact row]. Qed.
Lemma pack_weight G V K b q d p k (qfit:raw_fit G V q)(dfit:raw_fit G V d)(F:derives G(funded b q d p k))
 (row:derives G(ask K(width V)(wt b q d p k))):derives G(weight V K b q d p).
Proof. eapply give;[|exact row]. eapply transitive;[exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ F)))|].
 apply price;[eapply transitive;[exact(and_left _ _ _(and_right _ _ _(and_left _ _ _ F)))|apply ArithmeticSuccessorDeductions.successor_monotone,qfit]|exact dfit]. Qed.
Lemma map_ren f g xs:map(rn g)(map(rn f)xs)=map(rn(fun i=>g(f i)))xs.
Proof. rewrite map_map;apply map_ext;intro x;apply rename_term_comp. Qed.
Lemma open_two G V K B o xs B' o' ys Z
 (X:derives G(witness V K B o xs))(Y:derives G(witness V K B' o' ys))
 (use:forall J f k l,mv G J f->
 derives J(fact(rn f K)(Succ(rn f V))o(map(rn f)xs++[k]))->
 derives J(fact(rn f K)(Succ(rn f V))o'(map(rn f)ys++[l]))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(open_row _ _ _ _ _ _ _ X);intros J f k move _ first.
 pose proof(move _ Y) as second;rewrite witness_ren in second.
 eapply(open_row _ _ _ _ _ _ _ second);intros L g l more _ tail.
 rewrite !rename_term_comp,map_ren in tail;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use L (fun i=>g(f i))(rn g k)l).
 - intros A D;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(more _ (move _ D)).
 - pose proof(more _ first) as F;rewrite fact_rename,map_app,map_ren,!rename_term_comp in F;cbn [rename_term] in F;rewrite rename_term_comp in F;exact F.
 - exact tail.
Qed.
