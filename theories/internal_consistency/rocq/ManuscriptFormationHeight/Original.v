(** Every accepted original proof carries a height bound at its own physical
    code. Recursion uses the actual children in the source list. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationHeight Require Depth DepthView Construct.
From ManuscriptArithmeticDecoration Require TagInductionChildren RuleStorage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Payment.
From PTSrk.SelfConsistency Require Import ArithmeticSourceTreeInduction ArithmeticSourceModelWitnesses
 ArithmeticTermTowerBounds ArithmeticCheckerRules ArithmeticCallSyntax ArithmeticCallCongruence
 ArithmeticPairDeductions ArithmeticSuccessorDeductions ArithmeticInductionSyntax ArithmeticCallBounds ArithmeticEquality ArithmeticOrderDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticHornProofs.ArithmeticHornProofs
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction
 ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction ArithmeticTypedSourceGenerationRules.ArithmeticTypedSourceGenerationRules.
Local Abbreviation rn := rename_term.
Definition funding W V H := And(Depth.model V H)(Le(Workspace.price W)V).
Definition template := Depth.tree (Var 4)(Var 5)(Var 1)(Var 1).
Definition ambient := funding (Var 0)(Var 2)(Var 3).

Lemma value e c j:result template e c j=Depth.tree(e 2)(e 3)c c.
Proof. unfold result,template,Depth.tree,Depth.row;rewrite fact_subst;reflexivity. Qed.
Lemma small:bounded template.
Proof. apply fact_bounded. Qed.
Lemma available e:subst_formula e ambient=funding(e 0)(e 2)(e 3).
Proof. unfold ambient,funding,Workspace.price;cbn[subst_formula];rewrite Depth.model_sub,ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma funded_ren W V H f:rename_formula f(funding W V H)=funding(rn f W)(rn f V)(rn f H).
Proof. unfold funding,Workspace.price;cbn[rename_formula];rewrite Depth.model_ren,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.

Lemma at_rule cl (s:layout cl): local_with_prior template ambient cl s.
Proof.
 intros G e c cs funds raw root src children _ _ hist _.
 unfold assumptions in funds;rewrite available in funds;rewrite value.
 eapply(TagInductionChildren.open_list _ G (e 0)(e 1) cs (subgoals s) _ eq_refl raw children).
 intros J f move ps len same rows.
 unfold Depth.tree;rewrite DepthView.row_ren.
 pose proof(move _ root)as eqc;cbn[rename_formula]in eqc;rewrite !ArithmeticCallSyntax.pair_rename in eqc.
 pose proof(move _ funds)as m;rewrite funded_ren in m.
 pose proof(move _ hist)as prev;rewrite ArithmeticInductionSyntax.before_rename,property_rename in prev.
 pose proof(move _ (Payment.within _ _ _ _ _ 0 src))as bound.
 pose(j:=rn f(judgment s));pose(r:=rn f(rule_code s)).
 assert(eqroot:derives J(Eq(pair_term j(pair_term r(codes ps)))(rn f c))).
 { eapply ArithmeticEquality.transitivity;[|exact eqc].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact same]. }
 eapply two_equal;[exact eqroot|apply eq_reflexivity|].
 eapply(Construct.node J _ _ j r ps (rn f c)(rn f(e 0))(and_left _ _ _ m)(and_right _ _ _ m) bound).
 - exact(left_equality _ _ _ _ (symmetry _ _ _ eqroot)bound).
 - intros i p entry.
   assert(idx:i<length ps)by (apply nth_error_Some;rewrite entry;discriminate).
   replace p with (nth i ps Zero) by (eapply nth_error_nth;exact entry).
   assert(lt:derives J(Le(Succ(nth i ps Zero))(rn f c))).
   { eapply right_equality;[exact eqroot|]. eapply transitive.
     - apply ArithmeticSuccessorDeductions.successor_monotone,RuleStorage.component.
     - eapply transitive;[apply ArithmeticPairDeductions.right_bound|].
       apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound. }
   apply(DepthView.put _ _ _ _ _ _ lt).
   pose proof(prior _ template (acted f e)(rn f c)(nth i ps Zero) _ prev lt (rows i ltac:(lia)))as ih.
   rewrite value in ih;exact ih.
Qed.

Lemma cases:rule_cases_with_prior template ambient.
Proof. unfold rule_cases_with_prior;cbn[ArithmeticCheckerRules.rules cases_with_prior all_layouts fst snd];
 repeat split;first[apply at_rule|exact tt]. Qed.

Theorem from_tree G W R V H c j (raw:derives G(model W R(Succ W)))
 (M:derives G(Depth.model V H))(room:derives G(Le(Workspace.price W)V))
 (src:derives G(fact R(Succ W)Tree[c;j])):derives G(Depth.tree V H c c).
Proof.
 pose(e:=fun i=>nth i[W;R;V;H]Zero).
 assert(funds:assumptions G ambient e)by (unfold assumptions;rewrite available;exact(and_intro _ _ _ M room)).
 pose proof(tree_with_prior G template ambient e c j small cases funds raw src)as d;rewrite value in d;exact d.
Qed.
Print Assumptions from_tree.
