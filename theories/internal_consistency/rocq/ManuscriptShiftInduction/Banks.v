(** Allocate the replay tables at the source-relative widths before selecting
    any taggers.  The bank for converting the input Shifts is private. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftProgram
 ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticFiniteSetActions ArithmeticAdditionCancellation.
From ManuscriptCutOffset Require Bank Price Allocate.
From ManuscriptFundedBoard Require Board Three.
From ManuscriptFormationOperator Require Tiles.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation cap B:=(ArithmeticFiniteSetActions.capacity(Succ B)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition models W h S D O:=Three.models(Board.Q W h)(Board.V W h)(Bank.images W)S D O.
Definition auxiliary W h S v:=ArithmeticOffsetSubstitutionSetup.conditions(Bank.instance W(Board.Q W h)S v).

Lemma models_ren W h S D O f:rename_formula f(models W h S D O)=
 models(rn f W)(rn f h)(rn f S)(rn f D)(rn f O).
Proof. unfold models,Three.models;cbn [rename_formula];
 rewrite model_rename,Depth.model_ren,ArithmeticOffsetShiftProgram.model_rename,Board.q_ren,Board.v_ren,Allocate.images_ren;reflexivity. Qed.

Theorem open_tables G W h Z
 (use:forall J f,mv G J f->forall S D O v,le J S(cap(Board.Q(rn f W)(rn f h)))->
  le J D(cap(Board.V(rn f W)(rn f h)))->derives J(models(rn f W)(rn f h)S D O)->
  derives J(auxiliary(rn f W)(rn f h)S v)->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(Tiles.open_tables G(Board.Q W h)(Board.V W h)(Bank.images W));intros J f mf S D O sb db tab.
 rewrite Board.q_ren,Board.v_ren,Allocate.images_ren in tab;rewrite Board.q_ren in sb;rewrite Board.v_ren in db.
 set(P:=rn f W);set(c:=rn f h).
 change(derives J(models P c S D O))in tab.
 assert(room:le J(Bank.receiver P)(Board.Q P c)).
 { eapply transitive;[apply Price.scheduled|].
   eapply transitive;[apply ArithmeticTermTowerBounds.increasing|apply ArithmeticAdditionCancellation.extend_right]. }
 eapply(Allocate.with_bank J P(Board.Q P c)S _ (and_left _ _ _ tab)room).
 intros I g mg v bank;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(mg _ tab)as tables;rewrite models_ren in tables.
 unfold auxiliary;rewrite Board.q_ren in bank.
 change(derives I(auxiliary(rn g P)(rn g c)(rn g S)v))in bank.
 unfold P,c in bank,tables;rewrite !ArithmeticEquality.rename_term_comp in bank,tables.
 eapply(use I (fun i=>g(f i)) _ (rn g S)(rn g D)(rn g O)v);[| |exact tables|exact bank].
 - pose proof(mg _ sb)as bound;cbn[rename_formula]in bound;
   change(le I(rn g S)(cap(rn g(Board.Q(rn f W)(rn f h)))))in bound;rewrite Board.q_ren,!ArithmeticEquality.rename_term_comp in bound;exact bound.
 - pose proof(mg _ db)as bound;cbn[rename_formula]in bound;
   change(le I(rn g D)(cap(rn g(Board.V(rn f W)(rn f h)))))in bound;rewrite Board.v_ren,!ArithmeticEquality.rename_term_comp in bound;exact bound.
 Unshelve. intros A p;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(mg _ (mf _ p)).
Qed.
Print Assumptions open_tables.
