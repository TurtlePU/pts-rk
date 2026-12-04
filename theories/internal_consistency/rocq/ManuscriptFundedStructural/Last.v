(** Inspect the final physical edge at an arbitrary crossing. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticFiniteComprehension
 ArithmeticNormalHistoryTraversal ArithmeticPrefixRules ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticEquality ArithmeticTypedSourceApplicationRules
 ArithmeticDiscreteOrder ArithmeticInductionSyntax ArithmeticSourceModelWitnesses ArithmeticClauseInvariant ArithmeticBinaryConstructors.
From ManuscriptPassRounds Require Import RoundPath.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFundedVisit Require Live.
From ManuscriptFundedApplication Require Payment.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppBase.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation dg:=ArithmeticBoundedDigits.digitF.
Definition point e T i x:=dg T(Succ(CutSpine.word e))i x.
Lemma word_ren e f:rn f(CutSpine.word e)=CutSpine.word(act f e).
Proof. unfold CutSpine.word,Workspace.price;apply ArithmeticTermTowerBounds.iterate_rename. Qed.
Lemma point_ren e T i x f:rename_formula f(point e T i x)=point(act f e)(rn f T)(rn f i)(rn f x).
Proof. unfold point,CutSpine.word,Workspace.price;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename;cbn [rename_term];rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma tip_ren v f:rn f(CutSpine.tip v)=CutSpine.tip(act f v).
Proof. unfold CutSpine.tip,CutSpine.state;rewrite ArithmeticTypedSourceApplicationRules.codes_rename;reflexivity. Qed.
Lemma cert_ren e x f:rename_formula f(CutSpine.certified e x)=CutSpine.certified(act f e)(rn f x).
Proof. unfold CutSpine.certified;rewrite locals_ren;reflexivity. Qed.
Lemma link_ext mode e E v i x y(same:forall j,e j=E j):CutSpine.link mode e v i x y=CutSpine.link mode E v i x y.
Proof. rewrite <-!CutSpine.link_at;apply call_ext,same. Qed.
Lemma last G mode e T i len x Z
 (lines:derives G(rows(CutSpine.edge_code mode)T(CutSpine.word e)len e))(end0:derives G(point e T(Succ i)x))
 (pos:derives G(Le(Succ i)len))
 (use:forall J f,mv G J f->forall v a b,(forall j,j<12->derives J(Le(v j)(CutSpine.word(act f e))))->
 derives J(point(act f e)(rn f T)(rn f i)a)->derives J(Eq b(rn f x))->
 derives J(CutSpine.link mode(act f e)v(rn f i)a b)->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 pose proof(ArithmeticPrefixRules.use_row _ _ _ _ lines pos)as line0;rewrite RoundPath.at_index in line0.
 eapply(read_line _ _ _ _ _ _ _ line0);intros J f m a b fitA fitB data.
 pose proof(and_right _ _ _(and_right _ _ _ data))as action;rewrite CutSpine.edge_at in action.
 assert(p:derives J(point(act f e)(rn f T)(rn f i)a)).
 { unfold point;rewrite <-word_ren;exact(and_left _ _ _ data). }
 pose proof(m _ end0)as terminal;rewrite point_ren in terminal.
 assert(eq:derives J(Eq b(rn f x))).
 { eapply ArithmeticNormalHistoryTraversal.digit_unique;[exact(and_left _ _ _(and_right _ _ _ data))|].
   unfold point in terminal;rewrite word_ren;exact terminal. }
 eapply(RoundLogic.eliminate J 12 _ (CutSpine.template mode)[rn f i;a;b](act f e) _ action).
 intros K l next v limits link0;cbn [map]in link0;rewrite CutSpine.link_at in link0.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use K(fun j=>l(f j))(Live.compose _ _ _ _ _ m next)v(rn l a)(rn l b)).
 - intros j hi;pose proof(limits j hi)as h;rewrite word_ren in h;unfold CutSpine.word,Workspace.price,act,mapped in h|-*;rewrite ArithmeticEquality.rename_term_comp in h;exact h.
 - pose proof(next _ p)as pd;rewrite point_ren in pd;unfold point,CutSpine.word,Workspace.price,act,mapped in pd|-*;repeat rewrite ArithmeticEquality.rename_term_comp in pd;exact pd.
 - pose proof(next _ eq)as E;cbn [rename_formula]in E;rewrite ArithmeticEquality.rename_term_comp in E;exact E.
 - rewrite ArithmeticEquality.rename_term_comp in link0;erewrite <-link_ext;[exact link0|intro j;apply ArithmeticEquality.rename_term_comp].
Qed.
Definition known (mode:bool) e base x:=Or(Eq x base)(CutSpine.certified e x).
Lemma class_ren mode e base x f:rename_formula f(known mode e base x)=known mode(act f e)(rn f base)(rn f x).
Proof. unfold known;cbn[rename_formula];rewrite cert_ren;reflexivity. Qed.
Theorem classify G mode e T len i base x (root:derives G(point e T Zero base))
 (lines:derives G(rows(CutSpine.edge_code mode)T(CutSpine.word e)len e))
 (seen:derives G(point e T i x))(before:derives G(Le i len)):derives G(known mode e base x).
Proof.
 eapply or_elim;[exact(ArithmeticDiscreteOrder.discrete G Zero i(zero _ _))| |].
 - apply or_left;eapply ArithmeticNormalHistoryTraversal.digit_unique;[apply under,seen|].
   eapply ArithmeticNormalHistoryTraversal.digit_index;[apply here|apply under,root].
 - eapply(Payment.open_clock _ i _ (Payment.positive _ _ (here _ _))).
   intros J f j m pred;rewrite class_ren.
   assert(mv0:mv G J f)by(intros A h;apply m,under,h).
   pose proof(mv0 _ seen)as d;rewrite point_ren in d.
   pose(dg0:=ArithmeticNormalHistoryTraversal.digit_index _ _ _ _ _ _ (ArithmeticEquality.symmetry _ _ _ pred)d).
   pose proof(mv0 _ lines)as l;rewrite rows_ren in l;unfold CutSpine.word,Workspace.price in l;rewrite ArithmeticTermTowerBounds.iterate_rename in l.
   eapply(last J mode(act f e)(rn f T)j(rn f len)(rn f x)_ l dg0 (left_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _ pred)(mv0 _ before))).
   intros K g move t a b _ _ equal link0;rewrite class_ren;apply or_right.
   eapply(CutAppBase.shift_tip _ _ _ _ equal);exact(and_left _ _ _ link0).
Qed.
Print Assumptions classify.
