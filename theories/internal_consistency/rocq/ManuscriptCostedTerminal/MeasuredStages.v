(** Observation stages spend semantic cost while storing actual observer and
    cost rows in fixed windows. One quadratic edge consumes one stage. *)
From Stdlib Require Import List Lia.
From PTSrk.FiniteObservations Require Import ArithmeticEnvelope.
From ManuscriptObservationCost Require Import CostProgram.
From ManuscriptArithmeticTerminal Require Import FreshTest SortObservation.
From ManuscriptArithmeticTransport Require Import ObservationGrid.
From ManuscriptCostedTerminal Require Import MarkerCost.
From PTSrk.SelfConsistency Require Import ArithmeticExponentLaws ArithmeticMultiplicationLaws ArithmeticProductComparison ArithmeticMultiplicationOrder ArithmeticCallBounds ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockSubstitution ArithmeticGroundHornSyntax ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticDiscreteOrder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation block:=ArithmeticBoundedQuantifierBlocks.exists_block.
Local Abbreviation scale:=ArithmeticEnvelope.scale.
Local Abbreviation price:=ArithmeticEnvelope.price.
Definition ceiling j:=Exp(Mul(scale amount)(Exp j)).
Lemma seed_bound G:derives G(Le(scale amount)(ceiling Zero)).
Proof.
 unfold ceiling;eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower].
 apply right_equality with(t:=scale amount);[apply symmetry|apply reflexive].
 eapply ArithmeticEquality.transitivity;[apply multiplication_right,arithmetic,exponent_zero|apply ArithmeticMultiplicationLaws.one_right].
Qed.
Lemma ceiling_order G i j (le:derives G(Le i j)):derives G(Le(ceiling i)(ceiling j)).
Proof. apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone,ArithmeticExponentLaws.monotone,le. Qed.
Lemma advance G i k h (B:derives G(Le(scale k)(ceiling i)))(T:derives G(Le h(price k))):derives G(Le(scale h)(ceiling(Succ i))).
Proof.
 assert(square:derives G(Eq(ceiling(Succ i))(Mul(ceiling i)(ceiling i)))).
 { unfold ceiling;eapply ArithmeticEquality.transitivity;[apply exponential|apply ArithmeticExponentLaws.sum].
   eapply ArithmeticEquality.transitivity;[apply multiplication_right,arithmetic,exponent_successor|apply ArithmeticMultiplicationLaws.distribute_right]. }
 eapply transitive;[apply ArithmeticMultiplicationOrder.right_monotone,T|].
 eapply left_equality;[apply symmetry,ArithmeticEnvelope.scale_price|].
 eapply right_equality;[apply symmetry;exact square|apply ArithmeticProductComparison.monotone;exact B].
Qed.
Definition pair_rows (a:nat->term) t d p k:=accepted (a 0)(a 1)(a 2)(a 3) true selected world t probe d p k.
Definition charged a j t d p k:=And(pair_rows a t d p k)(Le(scale k)(ceiling j)).
Definition seen a j t:=block 3 (a 2)(charged(map_terms(up 3)a)(up 3 j)(up 3 t)(Var 2)(Var 1)(Var 0)).
Lemma rows_ren a t d p k f:rename_formula f(pair_rows a t d p k)=pair_rows(map_terms(rn f)a)(rn f t)(rn f d)(rn f p)(rn f k).
Proof. unfold pair_rows,accepted,ask,wt;cbn[rename_formula fst snd];rewrite !fact_rename;reflexivity. Qed.
Lemma rows_sub a t d p k f:subst_formula f(pair_rows a t d p k)=pair_rows(map_terms(st f)a)(st f t)(st f d)(st f p)(st f k).
Proof. unfold pair_rows,accepted,ask,wt;cbn[subst_formula fst snd];rewrite !fact_subst;reflexivity. Qed.
Lemma charged_ren a j t d p k f:rename_formula f(charged a j t d p k)=charged(map_terms(rn f)a)(rn f j)(rn f t)(rn f d)(rn f p)(rn f k).
Proof. unfold charged;cbn [rename_formula];rewrite rows_ren;reflexivity. Qed.
Lemma charged_sub a j t d p k f:subst_formula f(charged a j t d p k)=charged(map_terms(st f)a)(st f j)(st f t)(st f d)(st f p)(st f k).
Proof. unfold charged;cbn [subst_formula];rewrite rows_sub;reflexivity. Qed.
Local Ltac normalize_params:=unfold charged,pair_rows,map_terms;repeat rewrite ArithmeticBoundedClauseSyntax.up_rename;repeat rewrite ArithmeticGroundHornSyntax.lifted_up;reflexivity.
Lemma seen_ren a j t f:rename_formula f(seen a j t)=seen(map_terms(rn f)a)(rn f j)(rn f t).
Proof. unfold seen;rewrite ArithmeticBoundedClauseSyntax.block_rename,charged_ren;normalize_params. Qed.
Lemma seen_sub a j t f:subst_formula f(seen a j t)=seen(map_terms(st f)a)(st f j)(st f t).
Proof. unfold seen;rewrite BoundedObservation.block_sub,charged_sub;normalize_params. Qed.
Lemma small a j t:bounded(seen a j t).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded;unfold charged,pair_rows,accepted,ask,wt;cbn[fst snd].
 repeat first[apply fact_bounded|apply bounded_and|apply bounded_le]. Qed.
Lemma seen_ext a b j t (E:forall i,a i=b i):seen a j t=seen b j t.
Proof. unfold seen,charged,pair_rows,map_terms;rewrite !E;reflexivity. Qed.
Definition predicate:=ObservationGrid.Predicate seen seen_ren seen_sub small seen_ext.
Lemma put G a j t d p k (P:derives G(pair_rows a t d p k))(C:derives G(Le(scale k)(ceiling j))):derives G(seen a j t).
Proof.
 unfold seen;eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun i=>nth i [k;p;d] Zero)).
 - pose proof(and_right _ _ _ P) as r;intros [|[|[|i]]] h;try lia;apply ArithmeticDiscreteOrder.reflects;
   [exact(field_bound _ _ _ _ _ 3 r)|exact(field_bound _ _ _ _ _ 2 r)|exact(field_bound _ _ _ _ _ 1 r)].
 - rewrite charged_sub;unfold charged,pair_rows,map_terms;rewrite !ArithmeticLocalAssignments.assign_up;apply and_intro;assumption.
Qed.
Lemma view G a j t Z (H:derives G(seen a j t))
 (use:forall J f d p k,(forall A,derives G A->derives J(rename_formula f A))->
    derives J(pair_rows(map_terms(rn f)a)(rn f t)d p k)->derives J(Le(scale k)(ceiling(rn f j)))->derives J(rename_formula f Z)):
 derives G Z.
Proof. eapply (ArithmeticBoundedQuantifierBlocks.eliminate 3);[|exact H].
 apply (use _ (fun i=>3+i)(Var 2)(Var 1)(Var 0));[intros A r;apply under,ArithmeticBoundedQuantifierBlocks.push,r|eapply and_left;apply here|eapply and_right;apply here]. Qed.
Lemma grow G a i j t (B:derives G(Le i j))(D:derives G(seen a i t)):derives G(seen a j t).
Proof.
 eapply view;[exact D|]. intros J f d p k mv row paid;rewrite seen_ren.
 eapply put;[exact row|eapply transitive;[exact paid|apply ceiling_order;exact(mv _ B)]].
Qed.
Print Assumptions advance.
Print Assumptions put.
