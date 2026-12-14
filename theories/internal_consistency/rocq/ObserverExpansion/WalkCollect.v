(** Original EA totality for the demand-only graph on both checked opcodes. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Export WalkDescent.
From ObserverExpansion Require WalkTree WalkChildren.
From PTSrk.SelfConsistency Require Import ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution
 ArithmeticFiniteChoiceSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticTermTowerBounds ArithmeticAdditionOrder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Lemma setup_at z:subst_formula z(setup Var)=setup z.
Proof. unfold setup,WalkProgram.model,ObservationProgram.model;cbn [subst_formula];
 rewrite ArithmeticHornModelSubstitution.original_model_subst,!ArithmeticLeastModelSubstitution.least_subst,
 !ArithmeticHornModelSubstitution.relative_operator_subst,!ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma layer G z (tag:bool) a E y q d (M:reserve G z)(I:derives G(past z d))
 (O:derives G(source z (if tag then Tree else Children)[a;E;y;q;d])):derives G(task z tag a E y q d).
Proof. unfold task;apply ArithmeticBoundedQuantifierBlocks.introduce;unfold WalkSyntax.args;apply imp_intro,imp_intro.
 destruct tag;[eapply WalkTree.step|eapply WalkChildren.step]. all:first[apply under,here|apply here|do 2 apply under;
 first[pose proof(ArithmeticBoundedQuantifierBlocks.push 6 (z 5) _ _ M) as h;unfold ArithmeticQuantifierBlocks.raise in h;rewrite setup_ren in h;exact h|
 pose proof(ArithmeticBoundedQuantifierBlocks.push 6 (z 5) _ _ I) as h;unfold ArithmeticQuantifierBlocks.raise in h;rewrite past_ren in h;exact h|
 pose proof(ArithmeticBoundedQuantifierBlocks.push 6 (z 5) _ _ O) as h;unfold ArithmeticQuantifierBlocks.raise,source in h;rewrite fact_rename in h;exact h]].
Qed.
Lemma advance G z d tag (M:derives G(subst_formula z(setup Var)))(I:derives G(past z d)):
 derives G(BoundedWalk.instance (Views.count true false) (RowInduction.schema true false WalkSyntax.target)tag z d Var).
Proof. rewrite setup_at in M;rewrite RowInduction.matrix;apply imp_intro,imp_intro.
 change (derives (Eq(Var 4)d :: source z (if tag then Tree else Children) [Var 0;Var 1;Var 2;Var 3;Var 4]::G)
 (RowInduction.result WalkSyntax.target tag z [Var 0;Var 1;Var 2;Var 3;Var 4])).
 rewrite at_fields;eapply layer;[apply under,under;exact M| |apply under,here].
 match goal with |-derives ?J _=>
 pose proof(eq_subst J d (Var 4) (ArithmeticInductionSyntax.before (ArithmeticInductionSyntax.insert
 (BoundedWalk.prop(BoundedWalk.both 5 (RowInduction.schema true false WalkSyntax.target))z))(Var 0))) as eq end.
 unfold inst in eq;rewrite !ArithmeticFiniteChoiceSyntax.before_subst,!ArithmeticInductionSyntax.inst_insert_term in eq.
 apply eq;[apply symmetry,here|apply under,under;exact I].
Qed.
Theorem collect G z (tag:bool) k u b y a E q d i xs ds (M:reserve G z)
 (O:derives G(source z (if tag then Tree else Children)[a;E;y;q;d]))
 (C:derives G(raw z Substitute[k;u;b;y]))(S:derives G(start z i d xs ds)):
 derives G(result z tag k b q d i xs ds).
Proof. assert(m:derives G(subst_formula z(setup Var))) by (rewrite setup_at;exact M).
 pose proof(BoundedWalk.all 5 (RowInduction.schema true false WalkSyntax.target) (setup Var)
 (RowInduction.small true false WalkSyntax.target bounded_target) advance G z m) as all0.
 pose proof(all_elim _ _ d all0) as h;rewrite BoundedWalk.prop_inst in h.
 pose proof(RowInduction.actual _ true false WalkSyntax.target tag z d [a;E;y;q;d] eq_refl h O (eq_reflexivity _ _)) as row0.
 rewrite at_fields in row0;eapply use_task;eassumption.
Qed.
Definition params W R V H U K B:=choose[V;H;R;Succ W;W;U;K;B].
Definition width B:=ArithmeticTermTowerBounds.iterate 500 (ArithmeticTermTowerBounds.iterate 500 (BankSyntax.limit B)).
Theorem from_original G (tag:bool) W R V H U K B k u b y a E q d
 (rm:derives G(ArithmeticCheckerFacts.model W R(Succ W)))(om:derives G(ObservationProgram.model V R(Succ W)H))
 (wm:derives G(WalkProgram.model U R W K))(wfit:derives G(Le W B))(vfit:derives G(Le V B))(space:derives G(Le(width B)U))
 (C:derives G(fact R(Succ W)Substitute[k;u;b;y]))(O:derives G(fact H(Succ V)(if tag then Tree else Children)[a;E;y;q;d])):
 derives G(result (params W R V H U K B) tag k b q d Zero (atom GEmpty)(atom GEmpty)).
Proof. set(z:=params W R V H U K B). eapply collect;[|exact O|exact C|].
 - unfold reserve,setup;apply and_intro;[exact rm|apply and_intro;[exact om|apply and_intro;[exact wm|apply and_intro;[exact wfit|apply and_intro;assumption]]]].
 - apply and_intro;[|apply and_intro;apply BankBounds.constant].
   eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|eapply transitive;[exact(Rows.within _ _ _ _ _ 4 O)|exact vfit]].
Qed.
Print Assumptions collect.
Print Assumptions from_original.
