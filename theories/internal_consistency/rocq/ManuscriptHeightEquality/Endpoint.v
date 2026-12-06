(** A constructed equality proof can have an arbitrarily large code.
    Only its certified branch height is charged to this source phase. *)
From Stdlib Require Import List.
From ManuscriptHeightEquality Require Cases Resources Measured Premise AtHeight.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptErasedCutAgreement Require Agreement.
From ManuscriptUntaggedEquality Require Import Occurrence.
From ManuscriptUntaggedEquality Require OccurrenceRows PriorOccurrence.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourceTreeInduction ArithmeticSourcePremiseInduction
 ArithmeticSourceModelWitnesses ArithmeticTypedSourceApplicationRules ArithmeticSuccessorDeductions
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction.
Local Abbreviation rn:=rename_term.
Theorem from_tree G e p j (env:derives G(Resources.data e))(row:derives G(source e p j)):
 derives G(Measured.all_heights e p j).
Proof.
 assert(a:assumptions G (Resources.data Var)e)by(unfold assumptions;rewrite Resources.data_sub;exact env).
 pose proof(tree_with_prior G Measured.invariant _ e p j Measured.bounded_invariant
   (Cases.original Agreement.agrees) a (Resources.original _ _ env)row)as d.
 rewrite Measured.at_proof in d;exact d.
Qed.
Theorem at_height G e p h d D x y A n Z (env:derives G(Resources.data e))
 (row:derives G(source e p(ej d D x y A)))(height:derives G(Depth.tree(e 18)(e 19)p h))
 (fits:derives G(Le h(e 8)))(num:derives G(fact(e 1)(Succ(e 0))Natural[d;n]))
 (use:forall J f z,mv G J f->derives J(Le z(rn f(e 12)))->
   derives J(ArithmeticBoundedDigits.digitF(rn f(e 14))(rn f(e 13))(Occurrence.position(act f e)(rn f h))z)->
   derives J(OccurrenceRows.packet(act f e)z(rn f n)(rn f x)(rn f y))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(all:=from_tree _ _ _ _ env row).
 eapply(ArithmeticSourceModelWitnesses.with_digit _ _ _ _ _(Occurrence.position e h)_ (Resources.tower _ _ env)
   (AtHeight.fits _ _ _ env (ArithmeticSuccessorDeductions.successor_monotone _ _ _ fits))).
 intros J f z m cap digit;unfold Occurrence.position in digit;rewrite PriorOccurrence.pos_ren in digit.
 apply(use J f z m cap digit).
 pose proof(m _ all)as ih;rewrite Premise.measured_ren,ArithmeticTypedSourceApplicationRules.ej_rename in ih.
 pose proof(m _ row)as tree;rewrite source_rename,ArithmeticTypedSourceApplicationRules.ej_rename in tree.
 pose proof(m _ height)as ht;unfold Depth.tree in ht;rewrite DepthView.row_ren in ht.
 pose proof(m _ num)as nc;rewrite fact_rename in nc.
 exact(Measured.read _ (act f e)(rn f p)(rn f h)_ _ _ _ _ (rn f n)z ih ht tree nc (m _ fits)cap digit).
Qed.
Print Assumptions from_tree.
Print Assumptions at_height.
