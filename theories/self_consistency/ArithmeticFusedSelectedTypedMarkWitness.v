(** Choose the recursive source row and the selected rank decoration on a
    single mark. The row records the actual classifier, also when the same
    raw subject occurs under a different declaration. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDomainSyntax
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticInductionSyntax ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks
 ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticFusedZeroFrameWitnesses ArithmeticRankStampWitness ArithmeticRankStampNodes ArithmeticSelectedStampWitness
 ArithmeticSelectedDeclarations ArithmeticCheckerFacts ArithmeticFusedSelectedTypedMark.
Module ArithmeticFusedSelectedTypedMarkWitness.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation row:=ArithmeticFusedSelectedTypedMark.row.
Local Abbreviation W:=ArithmeticFusedSelectedTypedMark.width. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Definition signed X Z n D t T g l h:=And(payload X n D t g l h)(row X Z n D t T l).
Lemma signed_ren X Z n D t T g l h f:rename_formula f(signed X Z n D t T g l h)=signed(ren f X)(rn f Z)(rn f n)(rn f D)(rn f t)(rn f T)(rn f g)(rn f l)(rn f h).
Proof. unfold signed;cbn [rename_formula];rewrite payload_ren,ArithmeticFusedSelectedTypedMark.row_ren;reflexivity. Qed.
Lemma signed_sub X Z n D t T g l h f:subst_formula f(signed X Z n D t T g l h)=signed(sub f X)(st f Z)(st f n)(st f D)(st f t)(st f T)(st f g)(st f l)(st f h).
Proof. unfold signed;cbn [subst_formula];rewrite payload_sub,ArithmeticFusedSelectedTypedMark.row_sub;reflexivity. Qed.
Definition output X Z n D t T g:=ArithmeticBoundedQuantifierBlocks.exists_block 2(W X)
 (signed(lift 2 X)(up 2 Z)(up 2 n)(up 2 D)(up 2 t)(up 2 T)(up 2 g)(Var 1)(Var 0)).
Lemma output_ren X Z n D t T g f:rename_formula f(output X Z n D t T g)=output(ren f X)(rn f Z)(rn f n)(rn f D)(rn f t)(rn f T)(rn f g).
Proof. unfold output;rewrite ArithmeticBoundedClauseSyntax.block_rename,signed_ren,ren_lift,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma output_sub X Z n D t T g f:subst_formula f(output X Z n D t T g)=output(sub f X)(st f Z)(st f n)(st f D)(st f t)(st f T)(st f g).
Proof. unfold output;rewrite ArithmeticGroundHornSyntax.block_subst,signed_sub,sub_lift,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma bounded_output X Z n D t T g:bounded(output X Z n D t T g).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded;unfold signed;apply bounded_and;[|apply ArithmeticCheckerFacts.fact_bounded].
 unfold payload,ArithmeticRankStampWitness.payload,all_selected,point;repeat first[apply ArithmeticSelectedDeclarations.tracks_bounded|apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticBoundedQuantifierBlocks.alls_bounded|constructor]. Qed.
Definition close G X Z n D t T g l h (S:derives G(signed X Z n D t T g l h)):derives G(output X Z n D t T g).
Proof. pose(E:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ S)))).
 eapply(ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i:nat=>match i with 0=>h|_=>l end)).
 - intros [|[|i]] b;try lia;first[exact(ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 5 E)|exact(ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 3 E)].
 - rewrite signed_sub,assign_lift,!ArithmeticLocalAssignments.assign_up;exact S.
Defined.
Definition open_row G X Z n D t T g result (H:derives G(output X Z n D t T g))
 (go:forall K f l h,mv G K f->derives K(signed(ren f X)(rn f Z)(rn f n)(rn f D)(rn f t)(rn f T)(rn f g)l h)->derives K(rename_formula f result)):derives G result.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold ArithmeticQuantifierBlocks.raise;eapply(go _ (fun i=>2+i)(Var 1)(Var 0));[apply ArithmeticFusedZeroFrameWitnesses.raised|apply here]. Defined.
Local Ltac change_slot eq template:=match type of eq with derives ?G(Eq ?x ?y)=>let h:=fresh in pose proof(eq_subst G x y template eq)as h;
 unfold inst in h;rewrite !output_sub,!sub_shift in h;cbn [subst_term replace_zero]in h;rewrite !instantiate_shift_term in h;eapply h end.
Definition transport G X Z n D t T g m E u U v (N:derives G(Eq n m))(C:derives G(Eq D E))(A:derives G(Eq t u))(B:derives G(Eq T U))(V:derives G(Eq g v))
 (H:derives G(output X Z n D t T g)):derives G(output X Z m E u U v).
Proof.
 change_slot N(output(ren S X)(shift_term Z)(Var 0)(shift_term E)(shift_term u)(shift_term U)(shift_term v)).
 change_slot C(output(ren S X)(shift_term Z)(shift_term n)(Var 0)(shift_term u)(shift_term U)(shift_term v)).
 change_slot A(output(ren S X)(shift_term Z)(shift_term n)(shift_term D)(Var 0)(shift_term U)(shift_term v)).
 change_slot B(output(ren S X)(shift_term Z)(shift_term n)(shift_term D)(shift_term t)(Var 0)(shift_term v)).
 change_slot V(output(ren S X)(shift_term Z)(shift_term n)(shift_term D)(shift_term t)(shift_term T)(Var 0));exact H.
Defined.
End ArithmeticFusedSelectedTypedMarkWitness.
Print Assumptions ArithmeticFusedSelectedTypedMarkWitness.transport.
