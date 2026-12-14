(** Compare successor-depth codes before transporting a family formation.
    The two numerals may have been produced in independent original tables. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticNaturalFunctionality
 ArithmeticNaturalInjectivity ArithmeticCallArguments ArithmeticTypedSourceTreeViews.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptTaggedProduct Require Rule6.
From ManuscriptArithmeticDecoration Require TagInductionRules.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).

Lemma successor G W R Q S d n m ds dn
 (source:derives G(model W R(Succ W)))(main:derives G(model Q S(Succ Q)))(grow:derives G(Le W Q))
 (small:derives G(row W R Natural[d;n]))(large:derives G(row Q S Natural[d;m]))
 (child:derives G(row W R Natural[ds;Succ n]))(given:derives G(row Q S Natural[dn;Succ m])):
 derives G(Eq dn ds).
Proof.
 pose(copy:=fun xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ Natural xs grow source main).
 pose(eq:=ArithmeticNaturalFunctionality.natural_unique G Q S d m n main large(copy _ small)).
 eapply ArithmeticNaturalInjectivity.natural_injective;[exact main| |exact(copy _ child)].
 exact(two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(ArithmeticEquality.successor _ _ _ eq)given).
Qed.

Lemma occurrence_move G J f e tags d D u x (m:mv G J f)(a:Agreement.occurrence G e tags d D u x):
 Agreement.occurrence J(act f e)(rename_term f tags)(rename_term f d)(rename_term f D)(rename_term f u)(rename_term f x).
Proof.
 destruct a as [c A l h tr tag dim paid].
 refine(Agreement.Occurrence _ _ _ _ _ _ _ (rename_term f c)(rename_term f A)(rename_term f l)(rename_term f h) _ _ _ (m _ paid)).
 - pose proof(m _ tr)as t;rewrite fact_rename in t;cbn [map]in t;rewrite ArithmeticTypedSourceTreeViews.tj_rename in t;exact t.
 - pose proof(m _ tag)as t;unfold SubjectTags.row in t;rewrite fact_rename in t;cbn [map rename_term]in t;rewrite ?TagPackets.ceiling_ren in t;exact t.
 - pose proof(m _ dim)as t;unfold Depth.tree in t;rewrite DepthView.row_ren in t;exact t.
Qed.
Print Assumptions successor.
