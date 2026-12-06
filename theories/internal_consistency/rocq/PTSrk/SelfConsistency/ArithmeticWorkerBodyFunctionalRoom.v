(** Actual checker and worker queries for one additional application of a
    substituted lambda, bounded by the existing six-field replay reserve. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDigitBounds ArithmeticTermTowerBounds ArithmeticFusedZeroBinderPrice ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticStructuralCallBounds
 ArithmeticWorkerBodyAtomicResult ArithmeticWorkerBodyAtomicPrice ArithmeticWorkerBodyRankOneResult ArithmeticWorkerBodyRankOneOrigin
 ArithmeticHereditaryNormalSetup ArithmeticContextInsertionSyntax ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticExponentLaws.
Module ArithmeticWorkerBodyFunctionalRoom.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Definition variable:=unary TVar Zero.
Definition body h:=binary TApp variable h.
Lemma body_subst h f:subst_term f (body h)=body (subst_term f h).
Proof. unfold body,variable;rewrite ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma body_height:height (body (Var 0))=54. Proof. vm_compute;reflexivity. Qed.
Definition field G xs B:=forall i,i<length xs->derives G (Le (nth i xs Zero) B).
Definition tuple_widen G B xs (F:field G xs B): derives G (Le (tuple_term xs) (tuple_term (repeat B (length xs)))).
Proof. induction xs as [|x xs IH];[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact (F 0 ltac:(cbn;lia))|apply IH;intros i H;apply (F (S i));cbn;lia]. Defined.
Lemma head_height op k (K:k<=6):height (invoke op (repeat (Var 0) k))<=110.
Proof. destruct k as [|[|[|[|[|[|[|k]]]]]]];try lia;destruct op;vm_compute;lia. Qed.
Definition head G B op xs (K:length xs<=6) (F:field G xs B):
 derives G (Le (invoke op xs) (iterate 110 B)).
Proof.
 eapply transitive with (t:=invoke op (repeat B (length xs))).
 - apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply tuple_widen;exact F].
 - pose proof (expression_bound (invoke op (repeat (Var 0) (length xs))) G (fun _=>B) B (fun _=>reflexive _ _)) as H.
   rewrite ArithmeticCallSyntax.invoke_subst,map_repeat in H;cbn [subst_term] in H.
   eapply transitive;[exact H|apply height_monotone,head_height;exact K].
Defined.
Definition large w:=iterate 59 w.
Definition current G w x (X:derives G (Le x w)):derives G (Le x (large w)).
Proof. eapply transitive;[exact X|apply increasing]. Defined.
Definition output G w x (X:derives G (Le x (ArithmeticWorkerBodyRankOneResult.code w))):derives G (Le x (large w)).
Proof. eapply transitive;[exact X|eapply transitive;[apply ArithmeticWorkerBodyRankOneResult.tower_bound|]].
 apply height_monotone;rewrite ArithmeticWorkerBodyRankOneOrigin.price_height;lia. Defined.
Definition application G w h (H:derives G (Le h w)):derives G (Le (body h) (large w)).
Proof. eapply transitive;[apply (ArithmeticFusedZeroBinderPrice.one _ _ body_subst body_height);exact H|apply height_monotone;lia]. Defined.
Definition environment G w I u (Ibound:derives G (Le I (ArithmeticWorkerBodyAtomicResult.identity_limit w)))
 (U:derives G (Le u w)):derives G (Le (binary GExtend I u) (large w)).
Proof. eapply transitive with (t:=ArithmeticWorkerBodyAtomicResult.input_limit w).
 - eapply transitive;[|apply ArithmeticDigitBounds.extend_left];unfold binary;apply ArithmeticStructuralCallBounds.pair_monotone;
   [apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;assumption].
 - apply (ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticWorkerBodyAtomicPrice.input_subst ArithmeticWorkerBodyAtomicPrice.input_height),reflexive.
Defined.
Definition charge G N w op xs (room:derives G (Le (iterate 466 w) (worker_bound N)))
 (K:length xs<=6) (F:field G xs (large w)):derives G (Le (invoke op xs) (worker_bound N)).
Proof. eapply transitive;[apply head;[exact K|exact F]|].
 eapply transitive with (t:=iterate 466 w);[|exact room].
 change (derives G (Le (iterate 110 (iterate 59 w)) (iterate 466 w))).
 rewrite <-iterate_add;apply height_monotone;lia. Defined.
End ArithmeticWorkerBodyFunctionalRoom.
Print Assumptions ArithmeticWorkerBodyFunctionalRoom.charge.
