(** Induct on the six-rule typing certificate. The local branch argument handles the stored signed conversion. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFusedSymbolicVectorClock.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingRows TypingProgram TypingViews.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptDeletionWalk Require Rules Services ApplicationData.
From ManuscriptPricedDeletion Require Leaves.
From ManuscriptRetainedEntry Require Entry.
From ManuscriptRetainedChain Require Reached Point.
From ManuscriptRetainedRecursive Require Step.
From ManuscriptRetainedWalk Require Driver.
From ManuscriptConversionPrice Require Reserve.
From ManuscriptConversionWalk Require Request Dispatch Binder Application.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).

Local Lemma cases (convert:Dispatch.branch conversion) k(member:In k types):Dispatch.branch k.
Proof.
 destruct k;cbn in member;try solve[exfalso;intuition discriminate].
 all:try exact Binder.retained;try exact Application.application;try exact convert.
 all:intros G p a w d h r site price extra room kids raw ih.
 - exact(Point.leaf _ _ _ _ _ _ Leaves.sort_leaf(fun _=>codes[a 3])site price(eq_reflexivity _ _)).
 - exact(Point.leaf _ _ _ _ _ _ Leaves.variable_leaf(fun _=>codes[a 3])site price(eq_reflexivity _ _)).
 - exact(Point.leaf _ _ _ _ _ _ Leaves.product_leaf(fun _=>codes[a 3;a 4;a 5;a 6])site price(eq_reflexivity _ _)).
Qed.
Theorem induction (convert:Dispatch.branch conversion) G p x w d h r (site:Reached.site G p x w)(price:Step.prices G p x w d h)
 (extra:derives G(Reserve.extra w r d h))(room:derives G(Le(p 21)(p 25)))
 :derives G(Step.selected p x w d h).
Proof.
 assert(funded:derives G(subst_formula p Driver.ambient)).
 { change(derives G(And(subst_formula p(Services.fixed Var))(And(subst_formula p Entry.ambient)(Le(p 21)(p 25))))).
   rewrite Services.fixed_sub;exact(and_intro _ _ _ (Reached.fixed site)(and_intro _ _ _(Reached.ambient site)room)). }
 pose(all:=TypingInduction.over_typing Request.schema Driver.ambient Request.small(Dispatch.dispatch (cases convert))
 G p x(Reached.old site)funded(Reached.typing site)).
 exact(Request.invoke G p x w d h r all(Reached.zero site)(Reached.fits site)room(Reached.service site)price extra).
Qed.
Print Assumptions induction.
