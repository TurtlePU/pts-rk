(** Decode an original Children row while retaining the equation for its
    entire physical list. The continuation sees the source trees in order. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic StructuralCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticTreeDeductions
 ArithmeticSourceModelWitnesses ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules
 ArithmeticHornCases ArithmeticClauseArguments ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCallSyntax
 ArithmeticCallCongruence ArithmeticDomainSyntax ArithmeticInductionSyntax ArithmeticClauseRenaming.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses.
Local Abbreviation rn := rename_term.
Local Abbreviation kids W R ps js := (fact R (Succ W) Children [ps;codes js]).

Lemma empty G W R ps (model0:derives G (model W R (Succ W))) (list0:derives G (kids W R ps [])):
 derives G (Eq (codes []) ps).
Proof.
 eapply ArithmeticHornCases.checker; [|exact model0|exact (and_left _ _ _ list0)|exact (and_right _ _ _ list0)].
 split.
 - exact (ArithmeticClauseArguments.argument _ children_nil R (Succ W) Children
    [codes [];codes []] [ps;codes []] 0 eq_refl (here _ _)).
 - split; [|exact tt]. apply false_elim.
   match goal with |-derives ?C _=>pose proof (ArithmeticClauseArguments.argument C children_cons R (Succ W) Children
    [pair_term (Var 0) (Var 1);pair_term (Var 2) (Var 3)] [ps;codes []] 1 eq_refl (here _ _)) as impossible end.
   eapply (ArithmeticTreeDeductions.pair_small _ _ _ (tag_number GEmpty)); [cbn;lia|exact impossible].
Qed.

Lemma head G W R ps j js Z (model0:derives G (model W R (Succ W))) (list0:derives G (kids W R ps (j::js)))
 (use:forall J f, extends G J f -> forall p rest, derives J (Eq (pair_term p rest) (rn f ps)) ->
   derives J (fact (rn f R) (Succ (rn f W)) Tree [p;rn f j]) ->
   derives J (kids (rn f W) (rn f R) rest (map (rn f) js)) -> derives J (rename_formula f Z)):
 derives G Z.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate; [|exact (ArithmeticTypedSourceTreeViews.unpack_head G W R ps j (codes js) model0 list0)].
 apply (use _ _ (under_block 2 G W _) (Var 1) (Var 0)).
 - eapply and_left; apply here.
 - eapply and_left; eapply and_right; apply here.
 - rewrite <-ArithmeticTypedSourceApplicationRules.codes_rename. do 2 eapply and_right; apply here.
Qed.

Lemma mapped_nth f xs i : nth i (map (rn f) xs) Zero = rn f (nth i xs Zero).
Proof. change Zero with (rn f Zero) at 1. apply map_nth. Qed.

Theorem open_list count : forall G W R cs js Z, length js=count ->
 derives G (model W R (Succ W)) -> derives G (kids W R cs js) ->
 (forall J f, extends G J f -> forall ps:list term, length ps=count ->
   derives J (Eq (codes ps) (rn f cs)) ->
   (forall i, i<count -> derives J (fact (rn f R) (Succ (rn f W)) Tree [nth i ps Zero;rn f (nth i js Zero)])) ->
   derives J (rename_formula f Z)) -> derives G Z.
Proof.
 induction count as [|n rec]; intros G W R cs [|j js] Z len mm rows use; try discriminate.
 - rewrite <-(ArithmeticInductionSyntax.rename_identity Z). apply (use G (fun i=>i) ltac:(intros F h; now rewrite ArithmeticInductionSyntax.rename_identity) [] eq_refl).
   + rewrite ArithmeticClauseRenaming.term_identity. exact (empty _ _ _ _ mm rows).
   + intros;lia.

 - eapply (head _ _ _ _ _ _ _ mm rows). intros J f move p rest eqp tp tail.
   pose proof (move _ mm) as mm1; rewrite model_rename in mm1.
   eapply (rec J (rn f W) (rn f R) rest (map (rn f) js) _ ltac:(rewrite length_map;now inversion len) mm1 tail).
   intros K g more ps size eqps trees. rewrite ArithmeticDomainSyntax.rename_formula_comp.
   eapply (use K (fun i=>g(f i)) ltac:(intros F h; pose proof (more _ (move _ h)) as z; now rewrite ArithmeticDomainSyntax.rename_formula_comp in z) (rn g p::ps)).
   + cbn;now rewrite size.
   + pose proof (more _ eqp) as outer. cbn [rename_formula] in outer.
     rewrite ArithmeticCallSyntax.pair_rename,rename_term_comp in outer.
     eapply ArithmeticEquality.transitivity; [|exact outer]. apply ArithmeticCallCongruence.pair_equal; [apply eq_reflexivity|exact eqps].
   + intros [|i] bound.
     * pose proof (more _ tp) as h. rewrite fact_rename in h. cbn [map rename_term] in h.
       rewrite !rename_term_comp in h. exact h.
     * pose proof (trees i ltac:(lia)) as h. rewrite mapped_nth,!rename_term_comp in h. exact h.

Qed.
Print Assumptions open_list.
