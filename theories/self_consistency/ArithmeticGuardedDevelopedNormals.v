(** Independent greedy observations of two terms related by one
    superdevelopment agree at their normal endpoints and their original
    classifier grades, for arbitrary and possibly different lengths. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticProjectedRawInput ArithmeticSuperdevelopment
 ArithmeticWorkerBodyParallelProgram ArithmeticNormalHistorySyntax ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses
 ArithmeticGuardedUnequalClock ArithmeticGuardedUnequalRows ArithmeticGuardedUnequalModels ArithmeticGuardedObservedHistories ArithmeticGuardedHistoryComparison
 ArithmeticGreedyProductGrades ArithmeticGreedyClassifierGrades.
Module ArithmeticGuardedDevelopedNormals.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation support:=ArithmeticGuardedUnequalModels.support. Local Abbreviation edge:=ArithmeticGuardedUnequalClock.edge.
Definition at_store G p (m:support G p)(e:derives G(edge p(p 24)(p 25))):derives G(ArithmeticGuardedUnequalClock.answer p).
Proof.
 eapply (ArithmeticGuardedUnequalRows.walk support ArithmeticGuardedUnequalModels.moved
 (fun J q v=>ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ (ArithmeticGuardedUnequalModels.lh J q v))
 (fun J q v=>ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ (ArithmeticGuardedUnequalModels.rh J q v))
 ArithmeticGuardedUnequalModels.left_end ArithmeticGuardedUnequalModels.right_end ArithmeticGuardedUnequalModels.together
 G p (p 2)(p 7)(p 24)(p 25)m).
 unfold ArithmeticGuardedUnequalClock.inputs;apply and_intro;[apply reflexive|apply and_intro;[apply reflexive|]].
 apply and_intro;[exact (ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ (ArithmeticGuardedUnequalModels.lh _ _ m))|].
 apply and_intro;[exact (ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ (ArithmeticGuardedUnequalModels.rh _ _ m))|exact e].
Qed.
Definition slots (p q:nat->term)n x y u v k j L K w box A S H B F i:=
 nth i [p 0;p 5;k;L;u;q 0;q 5;j;K;v;n;A;H;S;w;box;p 1;p 2;p 3;p 4;q 1;q 2;q 3;q 4;x;y;B;F;p 6;p 7;q 6;q 7] Zero.
Theorem normal G P Q p q C R V H n x y u v k j L K
 (m:derives G (conditions P))(s:derives G(conditions Q))(mp:derives G(frame p))(mq:derives G(frame q))
 (r:derives G(ArithmeticCheckerFacts.model C R (Succ C)))(su:derives G(ArithmeticSuperdevelopment.model V R (Succ C) H))
 (scope:ArithmeticProjectedRawInput.scoped G n x)(dev:derives G(pass V H n x y))
 (hl:derives G(hist(p 0)(p 5)n x u k L))(hr:derives G(hist(q 0)(q 5)n y v j K))
 (nu:derives G(nf P n u))(nv:derives G(nf Q n v)):derives G(Eq u v).
Proof.
 eapply (ArithmeticGuardedObservedHistories.supply G p C R V H n x y _ r su scope dev);intros J f move w box A S T B F e fund.
 set (h:=slots (ren f p)(ren f q)(rn f n)(rn f x)(rn f y)(rn f u)(rn f v)(rn f k)(rn f j)(rn f L)(rn f K)w box A S T B F).
 eapply (at_store J h);[refine (ArithmeticGuardedUnequalModels.Support J h (rename_parameters f P)(rename_parameters f Q) _ _ _ _ _ _ _ _ _)|exact e].
 - rewrite <-conditions_rename;apply move;exact m.
 - rewrite <-conditions_rename;apply move;exact s.
 - pose proof(move _ nu)as z;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in z;exact z.
 - pose proof(move _ nv)as z;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in z;exact z.
 - pose proof(move _ mp)as z;rewrite ArithmeticParallelPassObservation.frame_rename in z;exact z.
 - pose proof(move _ mq)as z;rewrite ArithmeticParallelPassObservation.frame_rename in z;exact z.
 - pose proof(move _ hl)as z;rewrite ArithmeticNormalHistorySyntax.history_rename in z;exact z.
 - pose proof(move _ hr)as z;rewrite ArithmeticNormalHistorySyntax.history_rename in z;exact z.
 - exact fund.
Qed.
Theorem grades G P Q p q C R V H n D x y u v us vs du dv k j L K
 (r:derives G(ArithmeticCheckerFacts.model C R (Succ C)))(su:derives G(ArithmeticSuperdevelopment.model V R (Succ C)H))
 (scope:ArithmeticProjectedRawInput.scoped G n x)(dev:derives G(pass V H n x y))
 (left:ArithmeticGreedyProductGrades.reading G P p n D x u us du k L)
 (right:ArithmeticGreedyProductGrades.reading G Q q n D y v vs dv j K):derives G(And(Eq u v)(Eq du dv)).
Proof. destruct left as [m mp nu us0 hl];destruct right as [s mq nv vs0 hr].
 pose (same:=normal G P Q p q C R V H n x y u v k j L K m s mp mq r su scope dev hl hr nu nv).
 apply and_intro;[exact same|exact(ArithmeticGreedyClassifierGrades.agree G P Q n D u v us vs du dv m s same us0 vs0)].
Qed.
End ArithmeticGuardedDevelopedNormals.
Print Assumptions ArithmeticGuardedDevelopedNormals.normal.
Print Assumptions ArithmeticGuardedDevelopedNormals.grades.
