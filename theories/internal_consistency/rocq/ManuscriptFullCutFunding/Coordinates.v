(** Reindex the entire observed site across a witness elimination using
    pointwise register agreement. *)
From Stdlib Require Import List.
From ManuscriptFullCutFunding Require Hardware Stage Publication.
From ManuscriptFormationOperator Require Application.
From ManuscriptFormationGraph Require CutCodomain CutBranches.
From ManuscriptFundedBoard Require Board.
From ManuscriptCutOffset Require Allocate.
From ManuscriptFundedReplay Require Inputs.
From ManuscriptFundedEntrance Require Original.
From ManuscriptFullCutRoot Require Entrance.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticFormulaSubstitution ArithmeticTypedSourceTreeViews ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Lemma window W R a w p q S H O K L P F f i:
 act f(Stage.window W R a w p q S H O K L P F)i=
 Stage.window(rn f W)(rn f R)(act f a)(act f w)(rn f p)(rn f q)(rn f S)(rn f H)
 (rn f O)(rn f K)(rn f L)(rn f P)(rn f F)i.
Proof.
 do 27 (destruct i as [|i];[try reflexivity|]);try reflexivity.
 all: cbv beta iota delta [act Stage.window Entrance.window CutCodomain.window Stage.extras Nat.ltb Nat.leb nth].
 all: unfold Board.U,Board.b,ManuscriptFullCutFunding.Price.key;
 repeat first[rewrite Board.q_ren|rewrite Board.v_ren|rewrite Hardware.width_ren|rewrite Application.code_ren|
 rewrite ArithmeticTermTowerBounds.iterate_rename|rewrite ArithmeticTypedSourceTreeViews.tj_rename|rewrite Allocate.images_ren];reflexivity.
Qed.
Lemma site G e d c h y n g (same:forall i,e i=d i)(src:Stage.site G e c h y n g):
 Stage.site G d c h y n g.
Proof.
 destruct src as [setup ambient tables arg hd old dep cut fee nums];constructor.
 - replace (CutBranches.setup d)with(subst_formula d(CutBranches.setup Var))by(rewrite CutBranches.setup_sub;reflexivity).
   rewrite <-(ArithmeticFormulaSubstitution.subst_formula_ext _ e d same),CutBranches.setup_sub;exact setup.
 - rewrite <-Inputs.applied,<-(ArithmeticFormulaSubstitution.subst_formula_ext _ e d same),Inputs.applied;exact ambient.
 - rewrite <-(ArithmeticFormulaSubstitution.subst_formula_ext _ e d same);exact tables.
 - unfold Stage.arg in *;repeat rewrite <-same;exact arg.
 - repeat rewrite <-same;exact hd.
 - unfold CutCodomain.old in *;repeat rewrite <-same;exact old.
 - repeat rewrite <-same;exact dep.
 - repeat rewrite <-same;exact cut.
 - repeat rewrite <-same;exact fee.
 - unfold Original.data in *;repeat rewrite <-same;exact nums.
Qed.
Lemma operand e d u lu (same:forall i,e i=d i):Publication.operand e u lu=Publication.operand d u lu.
Proof. unfold Publication.operand,Stage.arg;repeat rewrite same;reflexivity. Qed.
Lemma family e d p c h b lb (same:forall i,e i=d i):Publication.family e p c h b lb=Publication.family d p c h b lb.
Proof. unfold Publication.family,CutCodomain.old;repeat rewrite same;reflexivity. Qed.
