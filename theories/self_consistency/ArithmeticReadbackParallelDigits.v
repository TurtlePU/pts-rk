(** Exact binary shape at any simultaneous digit in three separate genuine
    greedy tables. In the application case the left history must retain a
    non-lambda head; the two annotated binder constructors are unconditional. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticBinaryConstructors ArithmeticNormalHistorySyntax ArithmeticParallelPassObservation ArithmeticFusedZeroFrameWitnesses ArithmeticReadbackParallelNode ArithmeticReadbackParallelHistorySyntax ArithmeticReadbackParallelHistories.
Module ArithmeticReadbackParallelDigits.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticReadbackParallelHistorySyntax.ArithmeticReadbackParallelHistorySyntax ArithmeticReadbackParallelHistories.ArithmeticReadbackParallelHistories.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation rigid:=ArithmeticReadbackParallelNode.rigid.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Definition slots (p q r:nat->term) n l W X Y i z x y w' x' y' t f u j:=match j with
 |0=>p 0|1=>q 0|2=>r 0|3=>p 5|4=>q 5|5=>r 5|6=>n|7=>l|8=>W|9=>X|10=>Y|11=>i|12=>z|13=>x|14=>y|15=>w'|16=>x'|17=>y'|18=>t|19=>f|_=>u end.
Definition guard G (q:nat->term) mode l X:=forall K f,mv G K f->forall i x,derives K (Le i (rename_term f l))->derives K (digitF (rename_term f X) (Succ(rename_term f(q 0))) i x)->derives K (rigid mode x).
Theorem aligned G p q r mode n l W X Y i z x y w' x' y' t f u
 (P:derives G (frame p)) (Q:derives G (frame q)) (R:derives G (frame r))
 (H:derives G (hist (p 0) (p 5) n t w' l W)) (A:derives G (hist (q 0) (q 5) n f x' l X)) (B:derives G (hist (r 0) (r 5) (ArithmeticBinaryConstructors.next mode n) u y' l Y))
 (L:derives G (Le i l)) (DZ:derives G (digitF W (Succ(p 0)) i z)) (DX:derives G (digitF X (Succ(q 0)) i x)) (DY:derives G (digitF Y (Succ(r 0)) i y))
 (S0:derives G (Eq t (binary (tag mode) f u))) (N:guard G q mode l X):derives G (Eq z (binary (tag mode) x y)).
Proof.
 pose (s:=slots p q r n l W X Y i z x y w' x' y' t f u).
 apply (at_digit_shape G s mode);[intros [];assumption|intros [];assumption| |exact L|exact S0].
 intros K g m j a b stage d0 e0 h0.
 pose proof (m _ P) as pp;rewrite frame_rename in pp;pose proof (m _ Q) as qq;rewrite frame_rename in qq;pose proof (m _ R) as rr;rewrite frame_rename in rr.
 eapply (ArithmeticReadbackParallelNode.synchronize K (ren g p) (ren g q) (ren g r) mode (rename_term g n) (a whole) (a left) (a right) (b whole) (b left) (b right));[exact pp|exact qq|exact rr|exact e0|exact (h0 whole)|exact (h0 left)|exact (h0 right)|].
 eapply (N K g m j (b left));[apply ArithmeticCallBounds.forget_successor;exact stage|exact (d0 left)].
Qed.
End ArithmeticReadbackParallelDigits.
Print Assumptions ArithmeticReadbackParallelDigits.aligned.
