(** The original restricted matrix supplies a checker, its physical bottom
    proof and its binary length, and a funded source/pass tower for that
    same length. All witnesses are chosen inside the deduction. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticNumeralDeductions ArithmeticTreeCodes
 ArithmeticCheckerFacts ArithmeticTypedSourceTreeViews ArithmeticFundedSourceTrees ArithmeticDomainSyntax
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses
 ArithmeticCutTreeBudget ArithmeticTraceCutWorkspace ArithmeticClauseFormula ArithmeticCutCheckerTrace
 ArithmeticCheckerArithmetization ArithmeticDoubleTowerDomain.
From ManuscriptPassSize Require TraceWindow.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation root := ArithmeticTypedSourceTreeViews.root_point.
Local Abbreviation funded := ArithmeticTraceCutWorkspace.funded.

Lemma with_root G W p Z (input : derives G (ArithmeticFundedSourceTrees.interpretation W p))
 (use : forall J f, extends G J f -> forall R c t l,
   derives J (model (rn f W) R (Succ (rn f W))) ->
   derives J (root (rn f W) R (rn f p) c t l) -> derives J (funded (rn f W) l) ->
   derives J (rename_formula f Z)) : derives G Z.
Proof.
 eapply ex_elim; [exact input|].
 match goal with |-derives (?F::?C) _ =>
   pose (m:=under_binder G F); pose (original:=and_left _ _ _ (and_right _ _ _ (here C F)));
   pose (tree:=and_right _ _ _ (and_right _ _ _ (here C F))) end.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate; [|exact tree].
 match goal with |-derives (?F::?C) _ => pose (data:=here C F);
   lazymatch type of tree with derives ?old _ =>
   pose (n:=under_block 3 old (shift_term W) F) end end.
 unfold ArithmeticQuantifierBlocks.raise,shift_formula; rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use _ (fun i=>4+i) _ (Var 3) (Var 2) (Var 1) (Var 0)).
 - rewrite (TraceWindow.fourth W). pose proof (n _ original) as R; rewrite model_rename in R;exact R.
 - rewrite (TraceWindow.fourth W),(TraceWindow.fourth p);exact (and_left _ _ _ data).
 - rewrite (TraceWindow.fourth W);exact (and_right _ _ _ (and_right _ _ _ data)).
 Unshelve. intros A d. pose proof (n _ (m _ d)) as P. now rewrite ArithmeticDomainSyntax.rename_formula_comp in P.
Qed.

Definition resources W R p c t l h M b T i v := And (model W R (Succ W))
 (And (root W R p c t l) (TraceWindow.frame W l h M b T i v)).
Lemma resources_ren W R p c t l h M b T i v f : rename_formula f (resources W R p c t l h M b T i v) =
 resources (rn f W) (rn f R) (rn f p) (rn f c) (rn f t) (rn f l) (rn f h) (rn f M) (rn f b) (rn f T) (rn f i) (rn f v).
Proof. unfold resources;cbn [rename_formula];rewrite model_rename,ArithmeticTypedSourceTreeViews.root_point_rename,TraceWindow.frame_ren;reflexivity. Qed.

Theorem from_matrix G Z (cut : derives G (ArithmeticDomainSyntax.domain_at ArithmeticDoubleTowerDomain.domain 0))
 (accept : derives G (embed ArithmeticCheckerArithmetization.A))
 (use : forall J f, extends G J f -> forall R c t l h M b T i v,
   derives J (resources (rn f (Var 0)) R (rn f (Var 1)) c t l h M b T i v) ->
   derives J (rename_formula f Z)) : derives G Z.
Proof.
 eapply with_root; [exact (ArithmeticFundedSourceTrees.actual _ cut accept)|].
 intros J f inc R c t l raw proof funds.
 pose proof (ArithmeticCutTreeBudget.length_bound _ _ _ _ _ _ _ raw proof) as L.
 assert (large:derives J (Le (ArithmeticTreeCodes.numeral 2) (Succ l))) by
   (apply successor_right; eapply transitive; [apply (ArithmeticNumeralDeductions.order 76 2);lia|exact L]).
 eapply TraceWindow.from_funded; [exact funds|exact large|].
 intros K j more h M b T i v frame. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use _ (fun i=>j(f i)) _ (rn j R) (rn j c) (rn j t) (rn j l) h M b T i v).
 apply and_intro; [pose proof (more _ raw) as r;rewrite model_rename in r;exact r|].
 apply and_intro; [pose proof (more _ proof) as r;rewrite ArithmeticTypedSourceTreeViews.root_point_rename in r;exact r|exact frame].
 Unshelve. intros A d. pose proof (more _ (inc _ d)) as P. now rewrite ArithmeticDomainSyntax.rename_formula_comp in P.
Qed.
Print Assumptions with_root.
Print Assumptions from_matrix.
