(** Invert the original lookup in its source table. The predecessor index
    and its unshifted declaration stay bounded there even after promotion. *)
From Stdlib Require Import List.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticLookupViews ArithmeticModelCarrier
 ArithmeticSourceModelWitnesses ArithmeticBoundedQuantifierBlocks ArithmeticInductionSyntax
 ArithmeticClauseRenaming ArithmeticClauseFormula.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Local Abbreviation raw W R := (model W R (Succ W)).
Local Abbreviation rn := rename_term.
Local Abbreviation ext := (binary GExtend).

Theorem split G W R D A i Y Z (src : derives G (raw W R))
 (hit : derives G (row W R Lookup [ext D A;i;Y]))
 (newest : forall J f, mv G J f -> derives J (Eq (rn f i) Zero) ->
   derives J (row (rn f W) (rn f R) Shift [Zero;rn f A;rn f Y]) -> derives J (rename_formula f Z))
 (older : forall J f, mv G J f -> forall j X,
   derives J (Eq (rn f i) (Succ j)) -> derives J (row (rn f W) (rn f R) Lookup [rn f D;j;X]) ->
   derives J (row (rn f W) (rn f R) Shift [Zero;X;rn f Y]) -> derives J (rename_formula f Z)) :
 derives G Z.
Proof.
 pose (zero := ArithmeticLookupViews.zero_point R (Succ W) A i Y).
 pose (more := ArithmeticLookupViews.successor_view W R D i Y).
 eapply or_elim; [exact (ArithmeticLookupViews.lookup_view G W R D A i Y src hit)| |].
 - rewrite <-(ArithmeticInductionSyntax.rename_identity Z).
   apply (newest (zero::G) (fun j=>j)).
   + intros F h; rewrite ArithmeticInductionSyntax.rename_identity; exact (under _ _ _ h).
   + rewrite ArithmeticClauseRenaming.term_identity; exact (and_left _ _ _ (here G zero)).
   + rewrite !ArithmeticClauseRenaming.term_identity; exact (and_right _ _ _ (here G zero)).
 - eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2); [|exact (here G more)].
   match goal with |-derives (?B::_) _ =>
      pose (move := fun F (h:derives G F) =>
       ArithmeticSourceModelWitnesses.under_block 2 (more::G) W B F (under _ _ _ h)) end.
   apply (older _ _ move (Var 0) (Var 1)).
   + exact (and_left _ _ _ (here _ _)).
   + exact (and_left _ _ _ (and_right _ _ _ (here _ _))).
   + exact (and_right _ _ _ (and_right _ _ _ (here _ _))).
Qed.

Theorem promote G W R U P D A i Y Z (src : derives G (raw W R))
 (dst : derives G (raw U P)) (grow : derives G (Le W U))
 (hit : derives G (row W R Lookup [ext D A;i;Y]))
 (newest : forall J f, mv G J f -> derives J (Eq (rn f i) Zero) ->
   derives J (row (rn f U) (rn f P) Shift [Zero;rn f A;rn f Y]) -> derives J (rename_formula f Z))
 (older : forall J f, mv G J f -> forall j X,
   derives J (Eq (rn f i) (Succ j)) -> derives J (Le j (rn f W)) -> derives J (Le X (rn f W)) ->
   derives J (row (rn f U) (rn f P) Lookup [rn f D;j;X]) ->
   derives J (row (rn f U) (rn f P) Shift [Zero;X;rn f Y]) -> derives J (rename_formula f Z)) :
 derives G Z.
Proof.
 eapply (split G W R D A i Y Z src hit).
 - intros J f m edge shift. apply (newest J f m edge).
   pose proof (m _ src) as s; pose proof (m _ dst) as d; rewrite model_rename in s,d.
   exact (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (m _ grow) s d shift).
 - intros J f m j X edge tail shift.
   pose proof (m _ src) as s; pose proof (m _ dst) as d; rewrite model_rename in s,d.
   pose (copy := fun op xs => ArithmeticModelCarrier.original_fact J _ _ _ _ op xs (m _ grow) s d).
   exact (older J f m j X edge (Payment.within _ _ _ _ _ 1 tail) (Payment.within _ _ _ _ _ 2 tail)
                (copy _ _ tail) (copy _ _ shift)).
Qed.
Print Assumptions split.
Print Assumptions promote.
