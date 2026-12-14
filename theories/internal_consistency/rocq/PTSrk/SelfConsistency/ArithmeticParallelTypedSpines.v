(** The actual source application supplies three ordinary simultaneous substitutions. All three reach the prescribed number of parallel sweeps in the same finite graph. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticSourceModelWitnesses
 ArithmeticParallelPassBounds ArithmeticParallelPassModels ArithmeticParallelPassData ArithmeticParallelRoundSyntax ArithmeticParallelRoundStep ArithmeticParallelReplacementTrace
 ArithmeticParallelRoundResources ArithmeticBoundedDigits ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticTowerFixedIteration ArithmeticBoundedDigitSubstitution ArithmeticRawReplacementProgram ArithmeticBinaryConstructors
 ArithmeticWorkerBodyParallelInputs ArithmeticUniformRawReplacement ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticFusedZeroFrameProvider ArithmeticHereditaryNormalSetup ArithmeticWorkerBodyRankOneResult.
Module ArithmeticParallelTypedSpines.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticParallelPassBounds.ArithmeticParallelPassBounds ArithmeticParallelRoundSyntax.ArithmeticParallelRoundSyntax ArithmeticParallelRoundStep.ArithmeticParallelRoundStep
 ArithmeticParallelReplacementTrace.ArithmeticParallelReplacementTrace ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rawsize:=ArithmeticUniformRawReplacement.size.
Local Abbreviation extends:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pi:= (ArithmeticCheckerProgram.binary StructuralCodes.TPi).
Definition three P w R E f u A B r:=And (result P w R E f r) (And (result P w R E u r) (result P w R E (pi A B) r)).
Lemma three_rename P w R E f u A B r g:rename_formula g (three P w R E f u A B r)=three (map_fields (rename_term g) P) (rename_term g w) (rename_term g R) (rename_term g E) (rename_term g f) (rename_term g u) (rename_term g A) (rename_term g B) (rename_term g r).
Proof. unfold three;cbn [rename_formula];rewrite !result_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition start G h M b T n p w S R j E f u A B r (P:derives G (ready M p)) (F:derives G (ArithmeticTowerSyntax.segment h M b T))
 (J:derives G (row (setup h M b T n p) j w r)) (N:derives G (Le n w)) (MS:derives G (model (rawsize w) S (Succ (rawsize w))))
 (H:derives G (ArithmeticWorkerBodyParallelInputs.entries w S R n E f u A B)):derives G (three (setup h M b T n p) w R E f u A B r).
Proof. unfold three;apply and_intro;[|apply and_intro];(eapply one;[exact P|exact F|exact J|exact N|exact MS|]);
 [eapply and_left;exact H|do 2 eapply and_right;exact H|eapply and_left;eapply and_right;exact H]. Defined.
Definition saved w S R:=And (model (rawsize w) S (Succ (rawsize w)))
 (ArithmeticRawReplacementProgram.model (rawsize w) S (Succ (rawsize w)) R (Succ (rawsize w))).
Definition paid h b T j w r:=And (Le (ArithmeticParallelRoundResources.last (ArithmeticTowerFixedIteration.advance 306 j) r) h)
 (ArithmeticBoundedDigits.digitF T b j w).
Lemma paid_rename h b T j w r g:rename_formula g (paid h b T j w r)=paid (rename_term g h) (rename_term g b) (rename_term g T) (rename_term g j) (rename_term g w) (rename_term g r).
Proof. unfold paid,ArithmeticParallelRoundResources.last;cbn [rename_formula rename_term];rewrite ArithmeticTowerFixedIteration.advance_rename,ArithmeticBoundedDigitSubstitution.bounded_digit_rename;reflexivity. Qed.
Definition with_raw G w n E f u A B X (I:derives G (ArithmeticWorkerBodyParallelInputs.package w n E f u A B))
 (use:forall J g S R,extends G J g->derives J (ArithmeticWorkerBodyParallelInputs.stored (rename_term g w) S R (rename_term g n) (rename_term g E) (rename_term g f) (rename_term g u) (rename_term g A) (rename_term g B))->derives J (rename_formula g X)):derives G X.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact I];unfold raise;eapply (use _ (fun i=>2+i) (Var 1) (Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here].
Defined.
Theorem supply_rounds G h M b T n P Q w g0 r k C D E f u A B j X
 (H:derives G (ArithmeticWorkerBodyParallelInputs.data P Q w g0 k C n D E f u A B))
 (F:derives G (ArithmeticTowerSyntax.segment h M b T)) (J:derives G (paid h b T j w r))
 (use:forall K g S R p,extends G K g->
 derives K (saved (rename_term g w) S R)->derives K (ready (rename_term g M) p)->
 derives K (three (setup (rename_term g h) (rename_term g M) (rename_term g b) (rename_term g T) (rename_term g n) p)
 (rename_term g w) R (rename_term g E) (rename_term g f) (rename_term g u) (rename_term g A) (rename_term g B) (rename_term g r))->derives K (rename_formula g X)):
 derives G X.
Proof.
 assert (N:derives G (Le n w)) by (unfold ArithmeticWorkerBodyParallelInputs.data in H;ArithmeticWorkerBodyRankOneResult.select_from H).
 apply (ArithmeticParallelPassModels.all_tables G M);intros K g p mv bounds Ready.
 pose proof (ArithmeticWorkerBodyParallelInputs.chosen G P Q w g0 k C n D E f u A B H) as raw.
 pose proof (mv _ raw) as raw1;rewrite ArithmeticWorkerBodyParallelInputs.package_rename in raw1.
 pose proof (mv _ F) as F1;rewrite ArithmeticTowerRowSyntax.segment_rename in F1.
 pose proof (mv _ J) as J1;rewrite paid_rename in J1. pose proof (mv _ N) as N1.
 eapply (with_raw _ _ _ _ _ _ _ _ _ raw1);intros L z S R m stored.
 pose proof (m _ Ready) as R2;rewrite ready_rename in R2;pose proof (m _ F1) as F2;rewrite ArithmeticTowerRowSyntax.segment_rename in F2.
 pose proof (m _ J1) as J2;rewrite paid_rename in J2. pose proof (m _ N1) as N2;cbn [rename_formula] in N2.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use L (fun i=>z (g i)) S R (acted z p));[exact (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ mv m)| | |].
 - unfold saved;rewrite <-(rename_term_comp w z g);apply and_intro;[eapply and_left;exact stored|eapply and_left;eapply and_right;exact stored].
 - rewrite <-(rename_term_comp M z g);exact R2.
 - rewrite <-(rename_term_comp h z g),<-(rename_term_comp M z g),<-(rename_term_comp b z g),<-(rename_term_comp T z g),<-(rename_term_comp n z g),
   <-(rename_term_comp w z g),<-(rename_term_comp E z g),<-(rename_term_comp f z g),<-(rename_term_comp u z g),<-(rename_term_comp A z g),<-(rename_term_comp B z g),<-(rename_term_comp r z g).
   eapply start;[exact R2|exact F2|exact J2|exact N2|eapply and_left;exact stored|do 2 eapply and_right;exact stored].
Qed.
Theorem supply G h M b T n P Q w r k C D E f u A B j X
 (H:derives G (ArithmeticWorkerBodyParallelInputs.data P Q w r k C n D E f u A B))
 (F:derives G (ArithmeticTowerSyntax.segment h M b T)) (J:derives G (paid h b T j w r))
 (use:forall K g S R p,extends G K g->
 derives K (saved (rename_term g w) S R)->derives K (ready (rename_term g M) p)->
 derives K (three (setup (rename_term g h) (rename_term g M) (rename_term g b) (rename_term g T) (rename_term g n) p)
 (rename_term g w) R (rename_term g E) (rename_term g f) (rename_term g u) (rename_term g A) (rename_term g B) (rename_term g r))->derives K (rename_formula g X)):
 derives G X.
Proof. exact (supply_rounds G h M b T n P Q w r r k C D E f u A B j X H F J use). Qed.
End ArithmeticParallelTypedSpines.
Print Assumptions ArithmeticParallelTypedSpines.supply.

Print Assumptions ArithmeticParallelTypedSpines.supply_rounds.
