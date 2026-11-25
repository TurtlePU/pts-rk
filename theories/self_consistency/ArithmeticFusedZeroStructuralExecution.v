(** Consume the actual existential IH outputs for all structural siblings.
    In the application clause the function, argument and old computed type
    are three separate queries in the parent frame; the range is a query
    under the same shared lifted environment as the binder typing. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameActions ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroTypedApplication
 ArithmeticTypedReplacementSyntax ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameRules ArithmeticFusedZeroFrameLift ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroFrameOpening
 ArithmeticFusedZeroStructuralInputs ArithmeticJointApplicationAssembly ArithmeticFusedZeroHead ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticLiftedEnvironmentSyntax.
Module ArithmeticFusedZeroStructuralExecution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameActions.ArithmeticFusedZeroFrameActions
 ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameWitnesses.ArithmeticFusedZeroFrameWitnesses
 ArithmeticFusedZeroFrameRules.ArithmeticFusedZeroFrameRules ArithmeticFusedZeroStructuralInputs.ArithmeticFusedZeroStructuralInputs.
Definition binder F v z p X:=ArithmeticFusedZeroFrameLift.at_child F z (p 0) (p 1) (p 2) (v 12) (v 13) (v 14) X.
Definition pane v z X:=ArithmeticFusedZeroFrameLift.child z (v 12) (v 13) X.
Definition annotation_point F v p X AX:=ArithmeticFusedZeroFrameOpening.declaration F v (p 0) (p 1) (p 2) (p 7) X AX.
Definition range_point F v z p X Z BZ:=here_point F (pane v z X) (Succ (p 0)) (bctx p) (p 3) (unary TSort (p 9)) Z BZ.
Definition fun_point F v p fn FT:=here_point F v (p 0) (p 1) (p 4) (binary TPi (p 2) (p 3)) fn FT.
Definition arg_point F v p arg UT:=here_point F v (p 0) (p 1) (p 5) (p 2) arg UT.
Lemma binder_ren F v z p X f:rename_formula f (binder F v z p X)=binder (rename_family f F) (pmap f v) (pmap f z) (pmap f p) (rename_term f X).
Proof. apply ArithmeticFusedZeroFrameLift.at_rename. Qed.
Lemma annotation_ren F v p X AX f:rename_formula f (annotation_point F v p X AX)=
 annotation_point (rename_family f F) (pmap f v) (pmap f p) (rename_term f X) (rename_term f AX).
Proof. apply ArithmeticFusedZeroFrameOpening.declaration_ren. Qed.
Lemma range_ren F v z p X Z BZ f:rename_formula f (range_point F v z p X Z BZ)=
 range_point (rename_family f F) (pmap f v) (pmap f z) (pmap f p) (rename_term f X) (rename_term f Z) (rename_term f BZ).
Proof.
 unfold range_point,here_point,ArithmeticFusedZeroTypedApplication.point,pane;rewrite ArithmeticTypedReplacementSyntax.point_rename;
 cbn [ArithmeticFusedZeroFrameLift.child];rewrite bctx_ren,ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticLiftedEnvironmentSyntax.lifted_rename;reflexivity.
Qed.
Lemma fun_ren F v p fn FT f:rename_formula f (fun_point F v p fn FT)=fun_point (rename_family f F) (pmap f v) (pmap f p) (rename_term f fn) (rename_term f FT).
Proof. unfold fun_point;rewrite point_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma arg_ren F v p arg UT f:rename_formula f (arg_point F v p arg UT)=arg_point (rename_family f F) (pmap f v) (pmap f p) (rename_term f arg) (rename_term f UT).
Proof. apply point_ren. Qed.
Record siblings G F v r p z X AX Z BZ:Type:=Siblings {
 current:context G F v r p; selected:derives G (binder F v z p X);
 bounded:forall i,i<13->derives G (Le (z i) (box F));
 dom:derives G (annotation_point F v p X AX); cod:derives G (range_point F v z p X Z BZ)}.
Arguments current {G F v r p z X AX Z BZ} _.
Arguments selected {G F v r p z X AX Z BZ} _.
Arguments bounded {G F v r p z X AX Z BZ} _ _ _.
Arguments dom {G F v r p z X AX Z BZ} _.
Arguments cod {G F v r p z X AX Z BZ} _.
Definition moved G K f (m:move G K f) F v r p z X AX Z BZ (C:siblings G F v r p z X AX Z BZ):siblings K
 (rename_family f F) (pmap f v) r (pmap f p) (pmap f z) (rename_term f X) (rename_term f AX) (rename_term f Z) (rename_term f BZ).
Proof. constructor;[exact (lifted_context G K f m _ _ _ _ (current C))|rewrite <-binder_ren;exact (m _ (selected C))|
 intros i Hi;exact (m _ (bounded C i Hi))|rewrite <-annotation_ren;exact (m _ (dom C))|rewrite <-range_ren;exact (m _ (cod C))]. Defined.
Definition closed_product G F v p z X AX Z BZ (C:siblings G F v Product p z X AX Z BZ):derives G (goal F v Product p).
Proof.
 pose (s:=current C).
 exact (ArithmeticFusedZeroFrameRules.product G F v z (p 0) (p 1) (p 2) (p 3) X AX Z BZ (p 7) (p 8) (p 9) (p 10) (fixed s) (frame s)
 (selected C) (source s DomainType) (source s RangeType) (source s DomainGrade) (source s RangeGrade) (dom C) (cod C) (p 11) (p 12)
 (source s ParentType) (source s ParentNormal) (source s FormGrade) (source s FormMaximum)).
Defined.
Definition closed_lambda G F v p z X AX Z BZ (C:siblings G F v Abstraction p z X AX Z BZ):derives G (goal F v Abstraction p).
Proof.
 pose (s:=current C).
 pose proof (ArithmeticFusedZeroFrameLift.under G F z (p 0) (p 1) (p 2) (v 12) (v 13) (v 14) X (p 4) (p 3)
 (bounded C) (selected C) (container s) (ArithmeticFusedZeroHead.second _ _ ArithmeticBinaryConstructors.LamNode _ _ _
 (fixed s terminal_model) (source s ParentNormal)) (source s BodyIH)) as result.
 eapply (pair G F (pane v z X) (Succ (p 0)) (bctx p) (p 4) (p 3));[exact result|].
 intros K f m U KT body;rewrite goal_rename.
 pose (d:=moved G K f m _ _ _ _ _ _ _ _ _ C).
 pose (s':=current d). pose (p':=pmap f p).
 unfold here_point,ArithmeticFusedZeroTypedApplication.point,pane in body;cbn [ArithmeticFusedZeroFrameLift.child] in body;
 rewrite bctx_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticLiftedEnvironmentSyntax.lifted_rename in body.
 exact (ArithmeticFusedZeroFrameRules.abstraction K _ _ _ (p' 0) (p' 1) (p' 2) (p' 3) _ _ _ _ (p' 7) (p' 8) (p' 9) (p' 10)
 (fixed s') (frame s') (selected d) (source s' DomainType) (source s' RangeType) (source s' DomainGrade) (source s' RangeGrade)
 (dom d) (cod d) (p' 4) U KT (source s' ParentType) (source s' ParentNormal) (source s' BodyType) body).
Defined.
Definition finish_app G F v p z X AX Z BZ (C:siblings G F v Application p z X AX Z BZ) fn FT arg UT
 (Pf:derives G (fun_point F v p fn FT)) (Pu:derives G (arg_point F v p arg UT)):derives G (goal F v Application p).
Proof.
 pose (s:=current C). pose proof (ArithmeticJointApplicationAssembly.normal_fact G (origin F) (terminal F) ArithmeticNormalizedProgram.Normal
 [p 0;p 6] (fixed s origin_model) (fixed s terminal_model) (fixed s source_syntax) (fixed s source_normal) (source s ComputedNormal)) as normal.
 eapply (pair G F v (p 0) (p 1) (p 6) (unary TSort (p 9)));[exact (use G F v _ _ _ _ (small s) (source s ComputedIH) (frame s) normal)|].
 intros K f m V VT out;rewrite goal_rename.
 pose (d:=moved G K f m _ _ _ _ _ _ _ _ _ C). pose (s':=current d). pose (p':=pmap f p).
 pose proof (m _ Pf) as Fp;rewrite fun_ren in Fp. pose proof (m _ Pu) as Up;rewrite arg_ren in Up.
 rewrite ArithmeticArgumentPruning.unary_rename in out.
 exact (ArithmeticFusedZeroFrameRules.application K _ _ _ (p' 0) (p' 1) (p' 2) (p' 3) _ _ _ _ (p' 7) (p' 8) (p' 9) (p' 10)
 (fixed s') (frame s') (selected d) (source s' DomainType) (source s' RangeType) (source s' DomainGrade) (source s' RangeGrade)
 (dom d) (cod d) (p' 4) (p' 5) (p' 6) (p' 15) (p' 16) (p' 14) (p' 13) _ _ _ _ V VT
 (source s' ParentType) (source s' ParentNormal) (source s' FunctionType) (source s' ReadArgument) (source s' RawSubstitution)
 (source s' ReadComputed) (source s' ComputedNormal) Fp Up out).
Defined.
Definition with_function G F v p z X AX Z BZ (C:siblings G F v Application p z X AX Z BZ) fn FT
 (Pf:derives G (fun_point F v p fn FT)):derives G (goal F v Application p).
Proof.
 pose (s:=current C). eapply (pair G F v (p 0) (p 1) (p 5) (p 2)).
 - eapply use;[exact (small s)|exact (source s ArgumentIH)|exact (frame s)|].
   exact (ArithmeticFusedZeroHead.second _ _ ArithmeticBinaryConstructors.AppNode _ _ _ (fixed s terminal_model) (source s ParentNormal)).
 - intros K f m arg UT out;rewrite goal_rename.
   pose proof (m _ Pf) as FP;rewrite fun_ren in FP.
   eapply finish_app;[exact (moved G K f m _ _ _ _ _ _ _ _ _ C)|exact FP|exact out].
Defined.
Definition closed_app G F v p z X AX Z BZ (C:siblings G F v Application p z X AX Z BZ):derives G (goal F v Application p).
Proof.
 pose (s:=current C). eapply (pair G F v (p 0) (p 1) (p 4) (binary TPi (p 2) (p 3))).
 - eapply use;[exact (small s)|exact (source s FunctionIH)|exact (frame s)|].
   exact (ArithmeticFusedZeroHead.first _ _ ArithmeticBinaryConstructors.AppNode _ _ _ (fixed s terminal_model) (source s ParentNormal)).
 - intros K f m fn FT out;rewrite goal_rename. rewrite ArithmeticBinaryConstructors.binary_rename in out.
   eapply with_function;[exact (moved G K f m _ _ _ _ _ _ _ _ _ C)|exact out].
Defined.
Definition after_lift G F v r p z X AX (C:context G F v r p) (bound:forall i,i<13->derives G (Le (z i) (box F)))
 (child:derives G (binder F v z p X)) (domain:derives G (annotation_point F v p X AX)):derives G (goal F v r p).
Proof.
 eapply (pair G F (pane v z X) (Succ (p 0)) (bctx p) (p 3) (unary TSort (p 9))).
 - exact (ArithmeticFusedZeroFrameLift.under G F z (p 0) (p 1) (p 2) (v 12) (v 13) (v 14) X (p 3) (unary TSort (p 9))
 bound child (container C) (range _ _ _ _ _ C) (source C RangeIH)).
 - intros K f m Z BZ out;rewrite goal_rename.
   assert (d:siblings K (rename_family f F) (pmap f v) r (pmap f p) (pmap f z) (rename_term f X) (rename_term f AX) Z BZ).
   { constructor;[exact (lifted_context _ _ _ m _ _ _ _ C)|rewrite <-binder_ren;exact (m _ child)|
     intros i Hi;exact (m _ (bound i Hi))|rewrite <-annotation_ren;exact (m _ domain)|].
     unfold here_point,ArithmeticFusedZeroTypedApplication.point,pane in out;cbn [ArithmeticFusedZeroFrameLift.child] in out;
     rewrite bctx_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticLiftedEnvironmentSyntax.lifted_rename,ArithmeticArgumentPruning.unary_rename in out;exact out. }
   destruct r;[eapply closed_product|eapply closed_lambda|eapply closed_app];exact d.
Defined.
Definition execute G F v r p (C:context G F v r p):derives G (goal F v r p).
Proof.
 eapply (pair G F v (p 0) (p 1) (p 2) (unary TSort (p 7))).
 - exact (use G F v _ _ _ _ (small C) (source C DomainIH) (frame C) (annotation _ _ _ _ _ C)).
 - intros K f m X AX domain;rewrite goal_rename;rewrite ArithmeticArgumentPruning.unary_rename in domain.
   pose (s:=lifted_context _ _ _ m _ _ _ _ C). pose (P:=pmap f p). pose (V:=pmap f v). pose (F':=rename_family f F).
   assert (dom:derives K (annotation_point F' V P X AX)) by exact domain.
   pose proof (supply C K f m V (P 0) (P 1) (P 2) X AX (P 7) (P 8) (bctx P) (P 3) (unary TSort (P 9))
   (frame s) (source s DomainType) (source s RangeType) (annotation _ _ _ _ _ s) (source s DomainGrade) dom) as ext.
   eapply (ArithmeticFusedZeroFrameWitnesses.frame K F' (P 0) (P 1) (P 2) (V 12) (V 13) (V 14) X);[exact ext|].
   intros J g l z b Z;rewrite goal_rename.
   eapply after_lift;[exact (lifted_context _ _ _ l _ _ _ _ s)|exact b|exact Z|].
   rewrite <-annotation_ren;exact (l _ dom).
Defined.
End ArithmeticFusedZeroStructuralExecution.
Print Assumptions ArithmeticFusedZeroStructuralExecution.closed_app.
Print Assumptions ArithmeticFusedZeroStructuralExecution.execute.
