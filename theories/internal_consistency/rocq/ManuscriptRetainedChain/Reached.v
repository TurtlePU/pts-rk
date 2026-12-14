(** The guarded deletion call is retained at its own two service clocks.
    Bounds on the selected proof are supplied independently. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFormulaActions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingViews TypingProgram.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptDeletionWalk Require Invariant Services Abstraction.
From ManuscriptDeletionReach Require Request.
From ManuscriptReachInduction Require State.
From ManuscriptRetainedRoot Require Coordinates.
From ManuscriptRetainedEntry Require Entry View Credit.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Record site G (p x w:env):Type:=Site {
 ambient:derives G(subst_formula p Entry.ambient);
 fixed:derives G(Services.fixed p);
 old:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1));
 typing:derives G(TypingInduction.judgment p x);
 service:derives G(Coordinates.service p x w);
 zero:derives G(Eq(w 0)Zero);
 fits:forall i,i<16->derives G(Le(w i)(p 25))
}.
Arguments ambient {_ _ _ _}. Arguments fixed {_ _ _ _}. Arguments old {_ _ _ _}.
Arguments typing {_ _ _ _}. Arguments service {_ _ _ _}. Arguments zero {_ _ _ _}. Arguments fits {_ _ _ _}.
Theorem move G J f p x w (m:moves G J f)(s:site G p x w):site J(act f p)(act f x)(act f w).
Proof.
 constructor.
 - pose proof(m _ (ambient s))as row;rewrite ArithmeticFormulaActions.rename_subst_formula in row;exact row.
 - pose proof(m _ (fixed s))as row;rewrite Abstraction.fixed_ren in row;exact row.
 - pose proof(m _ (old s))as row;rewrite model_ren in row;exact row.
 - pose proof(m _ (typing s))as row;unfold TypingInduction.judgment in row;rewrite fact_rename in row;exact row.
 - pose proof(m _ (service s))as row;rewrite Coordinates.renamed in row;exact row.
 - exact(m _ (zero s)).
 - intros i hi;exact(m _ (fits s i hi)).
Qed.
Theorem child G p a w t clock (fund:derives G(subst_formula p Entry.ambient))
 (src:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))
 (data:View.data G p a w t)(credit:Credit.funded G p a w t clock):
 site G p(Abstraction.body_row a)(Credit.state a w t clock).
Proof.
 constructor;[exact fund|exact(fst(fst(fst(fst(View.parent data)))))|exact src|exact(View.old_child _ _ _ _ _ data)|
 exact(and_intro _ _ _ (Credit.inputs credit)(Credit.guard credit))|exact(Credit.zero credit)|exact(Credit.fits credit)].
Qed.
Print Assumptions child.
