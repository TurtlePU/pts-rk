(** Read a strict physical child from the common induction hypothesis. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Export WalkJoin.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticPairDeductions ArithmeticAdditionOrder ArithmeticFactTransport ArithmeticCallBounds ArithmeticFormulaActions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Definition past z d:=RowInduction.history true false WalkSyntax.target z d.
Lemma past_ren z d f:rename_formula f(past z d)=past(CostProgram.act f z)(rn f d).
Proof. apply BoundedWalk.past_ren. Qed.
Ltac move_walk f H := let p:=fresh in pose proof(f _ H) as p;unfold reserve,source,raw in p;
 rewrite ?past_ren,?WalkSyntax.result_ren,?WalkSyntax.point_ren,?start_ren,?setup_ren,?fact_rename in p;
 cbn [rename_formula rename_term map] in p;
 rewrite ?ArithmeticCallSyntax.pair_rename,?ArithmeticArgumentPruning.unary_rename,?ArithmeticBinaryConstructors.binary_rename in p;exact p.
Lemma child G z (tag:bool) D k u b y a E q h i xs ds (M:reserve G z)(I:derives G(past z D))
 (lt:derives G(Le(Succ h) D))(O:derives G(source z (if tag then Tree else Children)[a;E;y;q;h]))
 (C:derives G(raw z Substitute[k;u;b;y])) (S:derives G(start z i h xs ds)):derives G(result z tag k b q h i xs ds).
Proof. pose proof(RowInduction.here_prior _ true false WalkSyntax.target z D tag [a;E;y;q;h]
 (RowInduction.call_prior _ _ _ _ _ _ I) eq_refl lt O) as H;rewrite at_fields in H;eapply use_task; eassumption. Qed.
Definition zshift z:=CostProgram.act S z.
Lemma inst_z z t j:sub (replace_zero t)(zshift z) j=z j.
Proof. apply instantiate_shift_term. Qed.
Ltac transport_result eqn body arg:=
 lazymatch type of eqn with derives ?G (Eq ?x ?y)=>let h:=fresh in
 pose proof (eq_subst G x y body) as h;unfold inst in h;rewrite !WalkSyntax.result_sub,!instantiate_shift_term in h;
 unfold WalkSyntax.result,WalkSyntax.point,graph,CostProgram.act in h;
 rewrite ?inst_z in h;exact(h eqn arg) end.
Lemma result_k G z tag k b q d i xs ds t (H:derives G(Eq k t))(A:derives G(result z tag k b q d i xs ds)):derives G(result z tag t b q d i xs ds).
Proof. transport_result H (result (zshift z) tag (Var 0) (sh b) (sh q) (sh d) (sh i) (sh xs) (sh ds)) A. Qed.
Lemma result_b G z tag k b q d i xs ds t (H:derives G(Eq b t))(A:derives G(result z tag k b q d i xs ds)):derives G(result z tag k t q d i xs ds).
Proof. transport_result H (result (zshift z) tag (sh k) (Var 0) (sh q) (sh d) (sh i) (sh xs) (sh ds)) A. Qed.
Lemma result_q G z tag k b q d i xs ds t (H:derives G(Eq q t))(A:derives G(result z tag k b q d i xs ds)):derives G(result z tag k b t d i xs ds).
Proof. transport_result H (result (zshift z) tag (sh k) (sh b) (Var 0) (sh d) (sh i) (sh xs) (sh ds)) A. Qed.
Lemma result_d G z tag k b q d i xs ds t (H:derives G(Eq d t))(A:derives G(result z tag k b q d i xs ds)):derives G(result z tag k b q t i xs ds).
Proof. transport_result H (result (zshift z) tag (sh k) (sh b) (sh q) (Var 0) (sh i) (sh xs) (sh ds)) A. Qed.
Lemma start_d G z i d xs ds t (H:derives G(Eq d t))(A:derives G(start z i d xs ds)):derives G(start z i t xs ds).
Proof. apply and_intro;[eapply left_equality;[apply ArithmeticEquality.addition;[apply eq_reflexivity|exact H]|part 0 A]|exact(and_right _ _ _ A)]. Qed.
Lemma child_trans G z app D k l r y w u a E dom q d t i xs ds (M:reserve G z)(I:derives G(past z D))
 (eqD:derives G(Eq(witness app dom d t)D))
 (S:derives G(start z i (witness app dom d t) xs ds))
 (R:derives G(source z Children[a;E;w;dom;t]))(L:derives G(source z Tree[a;E;y;fnq app dom q;d]))
 (Cr:derives G(raw z Substitute[k;u;rsubj app l r;w]))(Cl:derives G(raw z Substitute[k;u;l;y]))
 (sizes:Rows.fits G(z 7)[k;l;r;dom;q;d;t]):
 derives G(result z app k (subj app l r)(tok app dom q)(witness app dom d t)i xs ds).
Proof.
 pose(right:=child _ _ false _ _ _ _ _ _ _ _ _ _ _ _ M I
 (right_equality _ _ _ _ eqD (right_lt _ app dom d t)) R Cr (initial_child _ _ _ _ _ _ _ S (right_lt _ app dom d t))).
 eapply use_result;[exact right|];intros J f mid paid p mv partial.
 destruct app;cbn [witness tok subj fnq rsubj] in *.
 all:walk_rewrite; rewrite ?ArithmeticCallSyntax.pair_rename in partial.
 all:match type of partial with derives _ (WalkSyntax.point ?z' _ _ _ _ _ _ _ _ _ _ _) =>
 pose proof(mv _ I) as past0;rewrite past_ren in past0;
 assert(M1:reserve J z') by (move_walk mv M);
 pose proof(mv _ S) as start0;rewrite start_ren in start0;rewrite ?ArithmeticCallSyntax.pair_rename in start0;
 pose proof(mv _ eqD) as eq0;cbn [rename_formula] in eq0;rewrite ?ArithmeticCallSyntax.pair_rename in eq0;
 pose proof(mv _ L) as head;unfold source in head;rewrite fact_rename in head;cbn [map rename_term] in head;rewrite ?ArithmeticCallSyntax.pair_rename in head;
 pose proof(mv _ Cl) as cut;unfold raw in cut;rewrite fact_rename in cut;cbn [map rename_term] in cut end.
 all:match goal with |-derives _ (result _ ?app _ _ _ _ _ _ _) =>
 pose(lt:=children_budget J app (rn f dom)(rn f d)(rn f t));
 pose(s:=next_child _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ start0 partial lt);
 pose(left:=child _ _ true _ _ _ _ _ _ _ _ _ _ _ _ M1 past0
 (right_equality _ _ _ _ eq0 (left_lt J app (rn f dom)(rn f d)(rn f t))) head cut s);
 eapply use_result;[exact left|] end.
 all:intros J2 g ys es e push last;walk_rewrite;cbn [rename_term] in last;rewrite ?ArithmeticCallSyntax.pair_rename in last.
 all:match goal with |-derives _ (result _ ?app _ _ _ _ _ _ _) =>
 eapply (WalkJoin.join _ _ app _ (rn g(rn f l))(rn g(rn f r))(rn g(rn f dom))(rn g(rn f q))(rn g(rn f d))(rn g(rn f t)));
 [move_walk push M1|move_walk push start0|move_walk push partial|exact last|] end.
 all:cbn [Rows.fits];repeat split;first [exact tt|
 match goal with |-derives _ (Le (rn ?g0 (rn ?f0 ?v)) _)=>
 assert(h:derives G(Le v(z 7))) by in_fields sizes;
 exact(push _ (mv _ h)) end].
Qed.
