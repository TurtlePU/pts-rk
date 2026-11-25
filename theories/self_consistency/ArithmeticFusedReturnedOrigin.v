(** A functional result on a rank-one spine_for mode retains the exact two grades
    of a proper source lambda. Its body and classified dependent codomain
    are available for the next zero-rank substitution in the extended source. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticBoundedBlockMapping ArithmeticCallBounds
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameActions ArithmeticFusedZeroFrameLeaves
 ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroStructuralInputs ArithmeticFusedSpineHead ArithmeticFusedSpineImages
 ArithmeticFusedRankOneEnvironmentReplay ArithmeticFusedReturnedProduct ArithmeticWorkerBodyParallelResetGrade.
Module ArithmeticFusedReturnedOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves
 ArithmeticFusedZeroFrameProvider.ArithmeticFusedZeroFrameProvider.
Local Abbreviation rn:=rename_term.
Local Abbreviation nn:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation act:=ArithmeticFusedZeroStructuralInputs.pmap.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation graded:=ArithmeticFusedReturnedProduct.grades.
Local Abbreviation source:=ArithmeticWorkerBodyParallelResetGrade.fields.
Local Abbreviation sort:=(unary TSort).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Record frame_for (mode:bool) G O S w v k C:Type:=FrameFor {
 models:ready G (layout O S w);
 supply:if mode then supplied_scoped G O S w else supplied G O S w;
 bounded:forall l,l<15->derives G (Le (v l)(box (layout O S w)));
 current:derives G (state (layout O S w) v k C)}.
Arguments models {mode G O S w v k C} _ _.
Arguments supply {mode G O S w v k C} _.
Arguments bounded {mode G O S w v k C} _ _ _.
Arguments current {mode G O S w v k C} _.
Definition frame:=frame_for false.
Definition Frame:=@FrameFor false.
Definition frame_scoped:=frame_for true.
Definition scoped_supply mode G O S w v k C (H:frame_for mode G O S w v k C):supplied_scoped G O S w.
Proof. destruct mode;[exact (supply H)|exact (scope_inputs _ _ _ _ (models H) (supply H))]. Defined.
Arguments scoped_supply {mode G O S w v k C} _.
Definition transfer_for (mode:bool) G K f (m:move G K f) O S w v k C (H:frame_for mode G O S w v k C):frame_for mode K (rename_parameters f O)(rename_parameters f S)(act f w)(act f v)(rn f k)(rn f C).
Proof. constructor.
 - intro i;unfold act;rewrite <-layout_ren,<-guard_rename;apply m,(models H).
 - destruct mode;intro i;unfold act.
   + rewrite <-needs_scoped_ren;apply m,(supply H).
   + rewrite <-needs_ren;apply m,(supply H).
 - intros l hl;exact (m _ (bounded H l hl)).
 - unfold act;rewrite <-layout_ren,<-ArithmeticFusedZeroFrameActions.state_ren;exact (m _ (current H)).
Qed.
Definition preserved O Q k C n D A t T r X Z B a i b j:=And (source O k C A t T r B a i b j) (graded Q n D X Z a i b j).
Lemma preserved_ren O Q k C n D A t T r X Z B a i b j f:rename_formula f (preserved O Q k C n D A t T r X Z B a i b j)=
 preserved (rename_parameters f O)(rename_parameters f Q)(rn f k)(rn f C)(rn f n)(rn f D)(rn f A)(rn f t)(rn f T)(rn f r)(rn f X)(rn f Z)(rn f B)(rn f a)(rn f i)(rn f b)(rn f j).
Proof. unfold preserved;cbn [rename_formula];rewrite ArithmeticWorkerBodyParallelResetGrade.fields_rename,ArithmeticFusedReturnedProduct.grades_ren;reflexivity. Qed.
Definition result O Q k C n D A t T r X Z:=exists_block 5 (normal_bound O) (preserved (up_parameters 5 O) (up_parameters 5 Q)
 (up 5 k)(up 5 C)(up 5 n)(up 5 D)(up 5 A)(up 5 t)(up 5 T)(up 5 r)(up 5 X)(up 5 Z)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)).
Lemma result_ren O Q k C n D A t T r X Z f:rename_formula f (result O Q k C n D A t T r X Z)=result (rename_parameters f O)(rename_parameters f Q)(rn f k)(rn f C)(rn f n)(rn f D)(rn f A)(rn f t)(rn f T)(rn f r)(rn f X)(rn f Z).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,preserved_ren,!up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Definition found_for (mode:bool) G O S w v k C A t T r X Z B a i b j (F:=layout O S w) (H:frame_for mode G O S w v k C)
 (TY:derives G (typing O k C (lam A t) T)) (NO:derives G (nn O k (lam A t)))
 (RC:derives G (replaced (terminal F) Zero (v 12)(v 14) T (pi X Z)))
 (L:derives G (source O k C A t T r B a i b j)):
 derives G (preserved O (destination F) k C (v 12)(v 13) A t T r X Z B a i b j).
Proof.
 assert (et:derives G (Eq T (pi A B))) by (get L).
 assert (ty:derives G (typing O k C (lam A t) (pi A B))) by (eapply ArithmeticFactTransport.transport;[|exact TY];eqs).
 assert (rc:derives G (replaced (terminal F) Zero (v 12)(v 14) (pi A B) (pi X Z))) by (eapply ArithmeticFactTransport.transport;[|exact RC];eqs).
 apply and_intro;[exact L|]. eapply (ArithmeticFusedReturnedProduct.from_lambda_scoped G O S w v k C A B t a i b j X Z);
 [exact (models H)|exact (scoped_supply H)|exact (bounded H)|exact (current H)|exact ty|exact NO|get L|apply and_intro;apply and_intro;get L|exact rc].
Qed.
Theorem retained_for (mode:bool) G O S w v k C A t T r X Z (F:=layout O S w) (H:frame_for mode G O S w v k C)
 (TY:derives G (typing O k C (lam A t) T)) (NO:derives G (nn O k (lam A t))) (CL:derives G (classified O r k C T))
 (RC:derives G (replaced (terminal F) Zero (v 12)(v 14) T (pi X Z))):
 derives G (result O (destination F) k C (v 12)(v 13) A t T r X Z).
Proof.
 unfold result;eapply (ArithmeticBoundedBlockMapping.map_block 5 (normal_bound O));[|exact (ArithmeticWorkerBodyParallelResetGrade.graded _ O k C A t T r (models H origin_model) NO TY CL)].
 match goal with |-derives (?I::?J) _=>pose (K:=I::J);pose (g:=fun i=>5+i);pose (m:=ArithmeticFusedZeroFrameWitnesses.raised 5 (normal_bound O) G I) end.
 pose proof (m _ TY) as ty;rewrite typing_rename,ArithmeticBinaryConstructors.binary_rename in ty.
 pose proof (m _ NO) as no;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in no.
 pose proof (m _ RC) as rc;rewrite replaced_rename,ArithmeticBinaryConstructors.binary_rename in rc.
 pose proof (f_equal terminal (layout_ren O S w g)) as term_eq.
 change (rename_parameters g (terminal F)=terminal (layout (rename_parameters g O)(rename_parameters g S)(act g w))) in term_eq.
change (derives K (replaced (rename_parameters g (terminal F)) Zero (rn g (v 12))(rn g (v 14))(rn g T)(pi (rn g X)(rn g Z)))) in rc.
 rewrite term_eq in rc.
 pose proof (f_equal destination (layout_ren O S w g)) as dest_eq.
 change (up_parameters 5 (destination F)=destination (layout (up_parameters 5 O)(up_parameters 5 S)(act g w))) in dest_eq.
 rewrite dest_eq.
 exact (found_for mode _ (up_parameters 5 O)(up_parameters 5 S)(act g w)(act g v)(rn g k)(rn g C)(rn g A)(rn g t)(rn g T)(rn g r)(rn g X)(rn g Z)
 (Var 4)(Var 3)(Var 2)(Var 1)(Var 0)(transfer_for mode _ _ _ m _ _ _ _ _ _ H) ty no rc (here _ _)).
Qed.
Definition located O Q k C n D t T r X Z A body:=And (Eq t (lam A body)) (And (Le (Succ body) t) (result O Q k C n D A body T r X Z)).
Definition origin O Q k C n D t T r X Z:=exists_block 2 t (located (up_parameters 2 O)(up_parameters 2 Q)
 (up 2 k)(up 2 C)(up 2 n)(up 2 D)(up 2 t)(up 2 T)(up 2 r)(up 2 X)(up 2 Z)(Var 1)(Var 0)).
Definition given_for (mode:bool) G O S w v k C t T r X Z A body (F:=layout O S w) (H:frame_for mode G O S w v k C)
 (TY:derives G (typing O k C t T)) (NO:derives G (nn O k t)) (CL:derives G (classified O r k C T))
 (RC:derives G (replaced (terminal F) Zero (v 12)(v 14) T (pi X Z))) (eq:derives G (Eq t (lam A body))):
 derives G (located O (destination F) k C (v 12)(v 13) t T r X Z A body).
Proof.
 apply and_intro;[exact eq|apply and_intro;[eapply ArithmeticOrderDeductions.right_equality;[apply symmetry;exact eq|apply ArithmeticBinaryConstructors.second_bound]|]].
 eapply (retained_for mode _ _ _ _ _ _ _ _ _ _ _ _ _ H);[eapply ArithmeticFactTransport.transport;[|exact TY];eqs|eapply ArithmeticFactTransport.transport;[|exact NO];eqs|exact CL|exact RC].
Qed.
Theorem headed_for (mode:bool) G O S w v k C t T r X Z (F:=layout O S w) (H:frame_for mode G O S w v k C)
 (TY:derives G (typing O k C t T)) (NO:derives G (nn O k t)) (CL:derives G (classified O r k C T))
 (L:derives G (lambda t))
 (RC:derives G (replaced (terminal F) Zero (v 12)(v 14) T (pi X Z))):
 derives G (origin O (destination F) k C (v 12)(v 13) t T r X Z).
Proof.
 unfold origin;eapply (ArithmeticBoundedBlockMapping.map_block 2 t);[|exact L].
 match goal with |-derives (?A::?J) _=>pose (K:=A::J);pose (g:=fun i=>2+i);pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 2 t G A) end.
 pose proof (mv _ TY) as ty;rewrite typing_rename in ty.
 pose proof (mv _ NO) as no;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in no.
 pose proof (mv _ CL) as cl;rewrite classified_rename in cl.
 pose proof (mv _ RC) as rc;rewrite replaced_rename,ArithmeticBinaryConstructors.binary_rename in rc.
 pose proof (f_equal terminal (layout_ren O S w g)) as term_eq.
 change (rename_parameters g (terminal F)=terminal (layout (rename_parameters g O)(rename_parameters g S)(act g w))) in term_eq.
 change (derives K (replaced (rename_parameters g (terminal F)) Zero (rn g (v 12))(rn g (v 14))(rn g T)(pi (rn g X)(rn g Z)))) in rc;rewrite term_eq in rc.
 pose proof (f_equal destination (layout_ren O S w g)) as dest_eq.
 change (up_parameters 2 (destination F)=destination (layout (up_parameters 2 O)(up_parameters 2 S)(act g w))) in dest_eq;rewrite dest_eq.
 exact (given_for mode K (up_parameters 2 O)(up_parameters 2 S)(act g w)(act g v)(rn g k)(rn g C)(rn g t)(rn g T)(rn g r)(rn g X)(rn g Z)
 (Var 1)(Var 0)(transfer_for mode _ _ _ mv _ _ _ _ _ _ H) ty no cl rc (here _ _)).
Qed.
Theorem spine_for (mode:bool) G O S N w v m k C t T r a b X Z (F:=layout O S w) (H:frame_for mode G O S w v k C)
 (TY:derives G (typing O k C t T)) (NO:derives G (nn O k t)) (CL:derives G (classified O r k C T))
 (R:derives G (ArithmeticFusedSpineHead.room (terminal F) N m))
 (D:derives G (ArithmeticFusedRankOneEnvironmentReplay.inputs (terminal F) m (v 12) k (v 14)))
 (I:derives G (ArithmeticFusedSpineImages.images N k (v 14)))
 (RT:derives G (replaced (terminal F) Zero (v 12)(v 14) t (lam a b)))
 (RC:derives G (replaced (terminal F) Zero (v 12)(v 14) T (pi X Z))):
 derives G (origin O (destination F) k C (v 12)(v 13) t T r X Z).
Proof. exact (headed_for mode _ _ _ _ _ _ _ _ _ _ _ _ H TY NO CL
 (ArithmeticFusedSpineHead.original G (terminal F) N m k (v 12)(v 14) t a b R D I RT) RC). Qed.
Definition transfer:=transfer_for false.
Definition transfer_scoped:=transfer_for true.
Definition found:=found_for false.
Definition found_scoped:=found_for true.
Definition retained:=retained_for false.
Definition retained_scoped:=retained_for true.
Definition given:=given_for false.
Definition given_scoped:=given_for true.
Definition headed:=headed_for false.
Definition headed_scoped:=headed_for true.
Definition spine:=spine_for false.
Definition spine_scoped:=spine_for true.
End ArithmeticFusedReturnedOrigin.
Print Assumptions ArithmeticFusedReturnedOrigin.retained.
Print Assumptions ArithmeticFusedReturnedOrigin.spine.

Print Assumptions ArithmeticFusedReturnedOrigin.spine_scoped.
