(** Read the budget attached to an actual child, using only the known
    physical shape of its parent and the height table's fixed point. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From ManuscriptFormationHeight Require Import Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require PassRows.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticCallBounds ArithmeticPairDeductions
 ArithmeticCallSyntax ArithmeticTreeDeductions ArithmeticArgumentPruning.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Lemma row_ren V H op c h f:rename_formula f(row V H op c h)=row(rn f V)(rn f H)op(rn f c)(rn f h).
Proof. unfold row;rewrite fact_rename;reflexivity. Qed.
Theorem inspect G V H op c h Z (M:derives G(Depth.model V H))(D:derives G(row V H op c h))
 (use:forall k,Depth.kind k=op -> forall J f a,mv G J f ->
  derives J(Eq(Depth.code k a)(rn f c))->derives J(Eq(Depth.budget k a)(rn f h))->derives J(Depth.test k a)->
  CostProgram.facts J(rn f V)(rn f H)(Depth.children k a)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ArithmeticRelativeHornCases.run;[|eapply ArithmeticRelativeHornCases.member_instance;
  [exact M|exact(and_left _ _ _ D)|exact(and_right _ _ _ D)]].
 assert(each:forall k,ArithmeticRelativeHornCases.branch(Depth.rule k)G V Zero Zero H(Succ V)(invoke op[c;h]) Z).
 { intro k;unfold ArithmeticRelativeHornCases.branch;set(r:=Depth.rule k);set(n:=ArithmeticClauseFormula.local_count(ArithmeticRelativeHornSyntax.body r)).
   pose(I:=here(ArithmeticBoundedQuantifierBlocks.context n V G)
    (ArithmeticRelativeHornActions.matrix r Zero Zero H(Succ V)(invoke op[c;h]))).
   destruct(Nat.eq_dec(opcode_number(Depth.kind k))(opcode_number op))as [same|bad].
   2:{ apply false_elim. pose proof(and_left _ _ _ I)as X.
    match type of X with derives ?J _ =>
      change(derives J (Eq(invoke(Depth.kind k)[Depth.code k Var;Depth.budget k Var])(ArithmeticClauseFormula.up n(invoke op[c;h]))))in X
    end.
    eapply(ArithmeticCallBounds.different_calls _ (Depth.kind k) op [Depth.code k Var;Depth.budget k Var] (map(rn(fun i=>n+i))[c;h])bad).
    unfold ArithmeticClauseFormula.up in X;rewrite <-ArithmeticCallSyntax.invoke_rename;exact X. }
   apply opcode_injective in same;subst op.
   apply(use k eq_refl _ (fun i=>n+i) Var (ArithmeticSourceModelWitnesses.under_block n G V _)).
   - exact(ArithmeticRelativeHornArguments.argument _ r Zero Zero H(Succ V)(Depth.kind k)[Depth.code k Var;Depth.budget k Var][c;h] 0 eq_refl I).
   - exact(ArithmeticRelativeHornArguments.argument _ r Zero Zero H(Succ V)(Depth.kind k)[Depth.code k Var;Depth.budget k Var][c;h] 1 eq_refl I).
   - pose proof(ArithmeticRelativeHornArguments.tests _ _ _ _ _ _ _ I)as T.
     destruct k;try apply eq_reflexivity;exact(and_left _ _ _ T).
   - destruct k;cbn[Depth.children CostProgram.facts];repeat first[split|exact tt|
     eapply(ArithmeticRelativeHornArguments.recursive_premise _ r Zero Zero H(Succ V)_ 0 _ _);
      [simpl;lia|reflexivity|exact I]|
     eapply(ArithmeticRelativeHornArguments.recursive_premise _ r Zero Zero H(Succ V)_ 1 _ _);
      [simpl;lia|reflexivity|exact I]].
 }
 repeat split;first[apply each|exact tt].
Qed.

Lemma forest_of_node G V H j r xs h (M:derives G(Depth.model V H))
 (node:derives G(tree V H(pair_term j(pair_term r xs))h)):derives G(forest V H xs h).
Proof.
 eapply(inspect _ _ _ _ _ _ _ M node);intros k ok J f a m shape level _ parts;destruct k;try discriminate.
 rewrite !ArithmeticCallSyntax.pair_rename in shape.
 pose(tail:=ArithmeticPairDeductions.second _ _ _ _ _
  (ArithmeticPairDeductions.second _ _ _ _ _ shape)).
 unfold forest;rewrite row_ren;exact(two_equal _ _ _ _ _ _ _ _ tail level (fst parts)).
Qed.
Definition below V H c h:=BEx h(And(Le(Succ(Var 0))(sh h))(tree(sh V)(sh H)(sh c)(Var 0))).
Lemma below_ren V H c h f:rename_formula f(below V H c h)=below(rn f V)(rn f H)(rn f c)(rn f h).
Proof. unfold below,BEx,tree;cbn[rename_formula];rewrite row_ren;cbn[rn];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma put G V H c h k (strict:derives G(Le(Succ k)h))(T:derives G(tree V H c k)):derives G(below V H c h).
Proof. apply(ex_intro _ _ k);unfold below,tree,row,inst;cbn[subst_formula subst_term replace_zero];
 rewrite fact_subst;cbn[map subst_term replace_zero];rewrite !instantiate_shift_term.
 exact(and_intro _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ strict)(and_intro _ _ _ strict T)).
Qed.
Theorem children_of_cons G V H p xs h (M:derives G(Depth.model V H))(F:derives G(forest V H(pair_term p xs)h)):
 derives G(And(below V H p h)(forest V H xs h)).
Proof.
 eapply(inspect _ _ _ _ _ _ _ M F);intros k ok J f a m shape level strict parts;destruct k;try discriminate.
 - apply false_elim;rewrite ArithmeticCallSyntax.pair_rename in shape.
   exact(ArithmeticTreeDeductions.pair_small _ _ _ (tag_number GEmpty)(tag_bound _)(symmetry _ _ _ shape)).
 - rewrite ArithmeticCallSyntax.pair_rename in shape;cbn[rename_formula];unfold forest;rewrite below_ren,row_ren.
   pose(head:=ArithmeticPairDeductions.first _ _ _ _ _ shape);pose(tail:=ArithmeticPairDeductions.second _ _ _ _ _ shape).
   apply and_intro.
   + eapply(put _ _ _ _ _ (a 3));[exact(right_equality _ _ _ _ level strict)|].
     exact(two_equal _ _ _ _ _ _ _ _ head (eq_reflexivity _ _)(fst parts)).
   + exact(two_equal _ _ _ _ _ _ _ _ tail level(fst(snd parts))).
Qed.
Theorem child G V H ps i p h (member:nth_error ps i=Some p)
 (M:derives G(Depth.model V H))(F:derives G(forest V H(codes ps)h)):derives G(below V H p h).
Proof. revert i member F;induction ps as [|x xs ih];intros [|i] member F;try discriminate.
 - injection member as E;subst p;exact(and_left _ _ _ (children_of_cons _ _ _ _ _ _ M F)).
 - exact(ih i member(and_right _ _ _ (children_of_cons _ _ _ _ _ _ M F))).
Qed.
Print Assumptions forest_of_node.
Print Assumptions child.
