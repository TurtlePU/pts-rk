From Stdlib Require Import List.
From ManuscriptMeasuredBinder Require Bank.
From ManuscriptFormationOperator Require Side Tiles Carriers.
From ManuscriptFormationGraph Require MeasuredRow.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticDomainSyntax ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation px:=Workspace.price.
Lemma join G J I f g (m:mv G J f)(l:mv J I g):mv G I(fun i=>g(f i)).
Proof. intros F P;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(l _ (m _ P)). Qed.
Theorem one G z Q S V H j c Z (dst:derives G(raw Q S))(dim:derives G(Depth.model V H))
 (raw_room:le G z Q)(depth_room:le G z V)(old:derives G(Side.saved z j c))
 (use:forall J f,mv G J f->forall p h,le J p(rn f z)->le J h(rn f c)->
  derives J(fact(rn f S)(Succ(rn f Q))Tree[p;rn f j])->
  derives J(Depth.tree(rn f V)(rn f H)p h)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Tiles.open_tables G z z Zero);intros J f mf R D K rb hb tab.
 pose proof(mf _ old)as saved;rewrite Side.moved in saved.
 pose(M:=and_left _ _ _ tab);pose(F:=and_left _ _ _(and_right _ _ _ tab)).
 pose(both:=Bank.common _ _ _ _ _ _ M F saved).
 eapply(MeasuredRow.take _ _ _ _ _ _ _ _ both);intros I g p h mg tree dep cost.
 pose proof(mg _ M)as src;rewrite model_rename in src.
 pose proof(mg _ F)as orig;rewrite Depth.model_ren in orig.
 pose(move:=join _ _ _ _ _ mf mg).
 rewrite ArithmeticDomainSyntax.rename_formula_comp. apply(use I _ move p h).
 - rewrite <-ArithmeticEquality.rename_term_comp;exact(Workspace.field _ _ _ _ _ 0 tree).
 - rewrite <-ArithmeticEquality.rename_term_comp;exact cost.
 - pose proof(move _ dst)as target;rewrite model_rename in target.
   eapply ArithmeticModelCarrier.original_fact;[|exact src|exact target|].
   + rewrite ArithmeticEquality.rename_term_comp;exact(move _ raw_room).
   + rewrite <- (ArithmeticEquality.rename_term_comp j g f);exact tree.
 - pose proof(move _ dim)as target;rewrite Depth.model_ren in target.
   eapply Carriers.height;[exact orig|exact target| |exact dep].
   rewrite ArithmeticEquality.rename_term_comp;exact(move _ depth_room).
Qed.
Print Assumptions one.
