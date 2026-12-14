(** A group of six-rule checkers with one underlying original service.
    Every table number has the bound returned by its own constructor. *)
From Stdlib Require Import List.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptSignedShift Require Allocated.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticOrderDeductions ArithmeticSourceModelWitnesses.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn := rename_term.
Local Abbreviation mapped f e := (RoundLogic.mapped (rn f) e).

Record group G W R n (width table : nat -> term) : Type := {
 raw_bound : derives G (Le R (Supply.price W));
 raw_model : derives G (model W R (Succ W));
 members : Supply.chosen n G (fun _ => Supply.typing) width W R table
}.

Lemma move_group G J f W R n width table (m : mv G J f)
 (F : group G W R n width table) :
 group J (rn f W) (rn f R) n (mapped f width) (mapped f table).
Proof.
 destruct F as [paid raw member]. constructor.
 - exact (m _ paid).
 - pose proof (m _ raw) as D; rewrite model_rename in D; exact D.
 - intros j hj. destruct (member j hj) as [price mdl]. split.
   + exact (m _ price).
   + change (derives G (TypingProgram.model (width j) R (Succ W) (table j))) in mdl.
     pose proof (m _ mdl) as D; rewrite TypingViews.model_ren in D; exact D.
Qed.

Theorem open_group G W n width Z
 (use : forall J f, mv G J f -> forall R table,
   group J (rn f W) R n (mapped f width) table -> derives J (rename_formula f Z)) :
 derives G Z.
Proof.
 eapply (Allocated.raw_table G W); intros I f m R bound raw.
 eapply (Supply.collect n I (fun _ => Supply.typing) (mapped f width) (rn f W) R).
 intros J g u table member. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply (use J _ (Supply.join _ _ _ _ _ m u) (rn g R) table).
 constructor.
 - pose proof (u _ bound) as D. change (derives J (Le (rn g R) (Supply.price (rn g (rn f W))))) in D.
   rewrite rename_term_comp in D; exact D.
 - pose proof (u _ raw) as D; rewrite model_rename in D; cbn [rename_term] in D.
   rewrite !rename_term_comp in D; exact D.
 - intros j hj. destruct (member j hj) as [cap model]. unfold RoundLogic.mapped in cap, model.
   rewrite !rename_term_comp in cap, model. rewrite ?(rename_term_comp W g f) in model. split; [exact cap|exact model].
Qed.
Print Assumptions open_group.
