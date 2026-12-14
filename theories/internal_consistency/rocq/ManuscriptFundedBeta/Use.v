(** Combine dependent choices while keeping the original caller's register
    indices and its single renaming of the result formula. *)
From Stdlib Require Import List.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require RoundPath.
From ManuscriptFormationGraph Require CutSpine CutAppGuards.
From ManuscriptFundedBeta Require Site Redex.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticOffsetShiftProgram ArithmeticSourceStageSelection.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Lemma reindex G mode e w a e' w' a' m dm A B s u l
 (ee:forall i,e i=e' i)(ew:forall i,w i=w' i)(ea:forall i,a i=a' i)
 (source:Site.picked G mode e w a m dm A B s u l):Site.picked G mode e' w' a' m dm A B s u l.
Proof.
 destruct source;constructor;unfold Site.fresh,CutAppGuards.fresh,Redex.lift,CutSpine.act_term in *;
 repeat rewrite <-ee;repeat rewrite <-ew;repeat rewrite <-ea;assumption.
Qed.
Lemma compose G J f mode e w a m dm Z(mv0:mv G J f)(use:Site.use G mode e w a m dm Z):
 Site.use J mode(act f e)(act f w)(act f a)(rn f m)(rn f dm)(rename_formula f Z).
Proof.
 intros K g A B s u l mv1 found;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use K _ A B s u l(ArithmeticSourceStageSelection.compose _ _ _ _ _ mv0 mv1)).
 rewrite !ArithmeticEquality.rename_term_comp in found.
 eapply reindex;[| | |exact found];intros i;apply ArithmeticEquality.rename_term_comp.
Qed.
Print Assumptions compose.
