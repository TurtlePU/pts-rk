(** Arbitrary-cutoff leaf selection with a private trace whose size depends
    solely on the two charged heights. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds
 ArithmeticArgumentPruning ArithmeticDomainSyntax ArithmeticFormulaActions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptDeletionWalk Require Import Invariant Services.
From ManuscriptDeletionWalk Require Abstraction.
From ManuscriptDeletionReach Require Request.
From ManuscriptDeletionJoint Require Six.
From ManuscriptDeletionConversion Require Bank.
From ManuscriptReachInduction Require State.
From ManuscriptPassCertificateCost Require Rewrite Double.
From ManuscriptPricedDeletion Require Leaves SmallTable.
From ManuscriptRetainedSelection Require Reach Selection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation score:=Double.score.
Local Abbreviation moves:=TypingViews.moves.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition width d h:=it 256(score d h).
Lemma width_ren d h f:rn f(width d h)=width(rn f d)(rn f h).
Proof. unfold width;rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition consume G p x w d h Z:=forall J f,moves G J f->forall q,
 derives J(Selection.paired(act f p)(act f x)(act f w)q)->
 le J q(Q(score(rn f d)(rn f h)))->derives J(rename_formula f Z).
Definition traced G p x w d h Z:=forall J f,moves G J f->forall S q,
 derives J(Selection.paired(act f p)(act f x)(act f w)q)->derives J(Rewrite.table(width(rn f d)(rn f h))S)->
 derives J(Rewrite.row(width(rn f d)(rn f h))S(Q(rn f d))(rn f(w 9))(rn f(x 0))q)->
 le J q(Q(score(rn f d)(rn f h)))->derives J(rename_formula f Z).
Theorem with_trace G p x w k tail d h Z (env:derives G(fixed p))(ready:derives G(Bank.ready p))(widths:derives G(Six.widths p))
 (old:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))(typing:derives G(TypingInduction.judgment p x))
 (req:derives G(request p x w))(zero:derives G(Eq(w 0)Zero))(visible:forall i,i<14->i<>9->le G(w i)(p 25))
 (reached:derives G(Request.test State.formula p x w))(shape:derives G(Eq(x 0)(unary(Leaves.tag k)tail)))
 (s:le G(w 11)(Q d))(l:le G(w 12)(Q d))(t:le G(w 13)(Q d))(arg:le G(w 9)(Q d))(body:le G(x 0)(Q h))
 (small:le G(score d h)(p 21))(use:traced G p x w d h Z):derives G Z.
Proof.
 eapply ex_elim;[exact(Rewrite.build G(width d h))|].
 match goal with |-derives (?A :: ?L) _=>pose(J:=A::L);pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);
    pose proof(and_right _ _ _(here L A))as table end.
 change(derives J(Rewrite.table(rn S(width d h))(Var 0)))in table;rewrite width_ren in table.
 pose proof(m _ env)as fixed1;rewrite Abstraction.fixed_ren in fixed1.
 pose proof(m _ ready)as ready1;rewrite Bank.ready_ren in ready1.
 pose proof(m _ widths)as w1;rewrite <-(Six.widths_sub p),ArithmeticFormulaActions.rename_subst_formula,Six.widths_sub in w1.
 pose proof(m _ old)as model1;rewrite TypingViews.model_ren in model1.
 pose proof(m _ typing)as tp;unfold TypingInduction.judgment in tp;rewrite fact_rename in tp.
 pose proof(m _ req)as rq;rewrite request_ren in rq.
 pose proof(m _ reached)as reach;rewrite Request.test_ren in reach.
 pose proof(m _ shape)as key;cbn [rename_formula]in key;rewrite ArithmeticArgumentPruning.unary_rename in key.
 pose(d':=rn S d);pose(h':=rn S h).
 assert(bill:SmallTable.budget J(score d' h')(width d' h')(Var 0)(Q d')(rn S(w 9))(rn S(x 0))d' h').
 { constructor;[exact table|apply reflexive|apply(ArithmeticTermTowerBounds.height_monotone 2 32 ltac:(lia))|apply reflexive|exact(m _ arg)|exact(m _ body)]. }
 pose(found:=Reach.select J(act S p)(act S x)(act S w)k(rn S tail)(Q d')(score d' h')(width d' h')(Var 0)d' h'
  fixed1 model1 tp rq(m _ zero)(fun i hi ex=>m _ (visible i hi ex))key ready1 w1 reach(m _ s)(m _ l)(m _ t)(m _ small)bill).
 change(derives J(rename_formula S Z)).
 eapply(Selection.read _ _ _ _ _ _ _ _ _ _ _ bill found);intros I f mv q pair row charge;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use I _ (Supply.join _ _ _ _ _ m mv)(rn f(Var 0))q).
 - unfold Selection.paired,mapped in pair|-*;repeat rewrite rename_term_comp in pair;exact pair.
 - pose proof(mv _ table)as model2;rewrite Rewrite.table_ren,width_ren in model2;repeat rewrite rename_term_comp in model2;exact model2.
 - unfold mapped,d',h' in row;rewrite width_ren in row;cbn [rn Double.ceiling]in row;repeat rewrite rename_term_comp in row;exact row.
 - unfold d',h' in charge;repeat rewrite rename_term_comp in charge;exact charge.
Qed.
Theorem at_reached C G p x w k tail d h Z (ambient:derives G(subst_formula p(Six.setup C)))(env:derives G(fixed p))
 (old:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))(typing:derives G(TypingInduction.judgment p x))
 (req:derives G(inputs p x w))(zero:derives G(Eq(w 0)Zero))(visible:forall i,i<14->i<>9->le G(w i)(p 25))
 (reached:derives G(Request.test State.formula p x w))(shape:derives G(Eq(x 0)(unary(Leaves.tag k)tail)))
 (s:le G(w 11)(Q d))(l:le G(w 12)(Q d))(t:le G(w 13)(Q d))(arg:le G(w 9)(Q d))(body:le G(x 0)(Q h))
 (small:le G(score d h)(p 21))(use:consume G p x w d h Z):derives G Z.
Proof.
 destruct(Six.resources _ _ _ ambient)as [[ready widths] extra].
 eapply(with_trace G p x w k tail d h Z env ready widths old typing(and_left _ _ _ req)zero visible reached shape s l t arg body small).
 intros J f m S q pair table row charge;exact(use J f m q pair charge).
Qed.
Print Assumptions with_trace.
Print Assumptions at_reached.
