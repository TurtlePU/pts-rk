(** Rebuild the two contracta's substitution square over a large temporary
    observer, then restrict the residual to the original path's fixed store. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticProjectedRawInput ArithmeticFusedZeroSelection ArithmeticSourceModelWitnesses
 ArithmeticSuperdevelopment ArithmeticSuperdevelopmentPass ArithmeticSuperdevelopmentComparisonTables ArithmeticSuperdevelopmentSubstitutionSupply
 ArithmeticFusedSymbolicHeadBeta ArithmeticFusedSymbolicHeadStore ArithmeticFusedSymbolicHeadOperations ArithmeticGuardedSubstitutionSweep ArithmeticModelCarrier ArithmeticSuccessorDeductions.
Module ArithmeticFusedSymbolicHeadBetaSquare.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation ready:=ArithmeticFusedSymbolicHeadStore.ready. Local Abbreviation step:=ArithmeticFusedSymbolicHeadStore.step.
Local Abbreviation lam:=(binary TLam). Local Abbreviation lim:=ArithmeticSuperdevelopmentSubstitutionSupply.limit.
Local Ltac member xs:=unfold xs;repeat first [apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further].
Theorem compare G b p n A B C D a x u v (M:derives G (ready b p))
 (width:derives G (Le (Add n u)b))(st:sc G n u)(sb:sc G (Succ n)B)(sa:sc G n a)
 (op:derives G (step p n (lam A B)(lam C D)))(arg:derives G (step p n a x))
 (before:derives G (raw (p 1)(p 3)B a u))(after:derives G (raw (p 1)(p 3)D x v)):
 derives G (step p n u v).
Proof.
 destruct sb as [BB [RB [mb scb]]],sa as [BA [RA [ma sca]]].
 pose (xs:=[v;u;x;a;D;B;n]);pose (L:=sum xs);pose (aux:=[p 0;p 1;BB;BA;lim L]);pose (W:=sum aux).
 eapply (ArithmeticSuperdevelopmentComparisonTables.tables G W W);intros K f R H F m mr mh mf.
 pose proof (m _ M) as mm;rewrite ArithmeticFusedSymbolicHeadStore.ready_ren in mm.
 rewrite ArithmeticFusedSymbolicHeadOperations.step_ren.
 eapply (ArithmeticFusedSymbolicHeadStore.restrict _ _ _ _ _ _ _ _ _ _ mm mr mh (m _ width)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m st)).
 assert (pay:forall t,ArithmeticFusedZeroSelection.position t aux->derives K (Le (rn f t)(rn f W))) by (intros t inside;exact (m _ (ArithmeticFusedZeroSelection.component G aux t inside))).
 assert (price:derives K (Le (lim (rn f L))(rn f W))) by (rewrite <-ArithmeticSuperdevelopmentSubstitutionSupply.limit_rename;apply pay;member aux).
 pose (sq:=ArithmeticSuperdevelopmentSubstitutionSupply.square _ _ _ _ _ _ _ _ mf mr mh price price price).
 pose (previous:=and_left _ _ _ mm);pose (previous_super:=and_left _ _ _ (and_right _ _ _ mm)).
 assert (inc:derives K (Le (rn f(p 1))(rn f W))) by (apply pay;member aux).
 pose (lift:=ArithmeticSuperdevelopmentPass.lift K (rn f(p 0))(rn f W) (rn f(p 3)) (Succ(rn f(p 1))) R (Succ(rn f W))(rn f(p 4)) H).
 eapply (ArithmeticFusedSymbolicHeadBeta.residual _ _ _ _ _ _ (rn f n)(rn f A)(rn f B)(rn f C)(rn f D)(rn f a)(rn f x)(rn f u)(rn f v) mh sq).
 - intros j bound;destruct j as [|[|[|[|[|[|[|j]]]]]]];cbn [nth] in *;try (cbn in bound;lia).
   all:match goal with |-derives _ (Le (rn ?g ?a) _)=>apply (m (Le a L));unfold L,xs;ArithmeticFusedZeroSelection.pick end.
 - pose proof (m _ scb) as h;rewrite fact_rename in h;pose proof (m _ mb) as mo;rewrite model_rename in mo;eapply (ArithmeticModelCarrier.original_fact K (rn f BB)(rn f W));[apply pay;member aux|exact mo|exact mf|exact h].
 - pose proof (m _ sca) as h;rewrite fact_rename in h;pose proof (m _ ma) as mo;rewrite model_rename in mo;eapply (ArithmeticModelCarrier.original_fact K (rn f BA)(rn f W));[apply pay;member aux|exact mo|exact mf|exact h].
 - pose proof (m _ op) as z;rewrite ArithmeticFusedSymbolicHeadOperations.step_ren,!binary_rename in z.
   eapply lift;[apply pay;member aux|apply ArithmeticSuccessorDeductions.successor_monotone,inc|eapply ArithmeticModelCarrier.original_included;[exact inc|exact previous|exact mr]|exact previous_super|exact mh|exact z].
 - pose proof (m _ arg) as z;rewrite ArithmeticFusedSymbolicHeadOperations.step_ren in z.
   eapply lift;[apply pay;member aux|apply ArithmeticSuccessorDeductions.successor_monotone,inc|eapply ArithmeticModelCarrier.original_included;[exact inc|exact previous|exact mr]|exact previous_super|exact mh|exact z].
 - pose proof (m _ before) as h;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in h;eapply ArithmeticModelCarrier.original_fact;[exact inc|exact previous|exact mr|exact h].
 - pose proof (m _ after) as h;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in h;eapply ArithmeticModelCarrier.original_fact;[exact inc|exact previous|exact mr|exact h].
Qed.
End ArithmeticFusedSymbolicHeadBetaSquare.
Print Assumptions ArithmeticFusedSymbolicHeadBetaSquare.compare.
