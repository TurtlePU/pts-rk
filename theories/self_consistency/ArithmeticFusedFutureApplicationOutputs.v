(** Identify all five application classifiers using the actual worker calls.
    The output witnesses are preserved, including their guarded typings. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax ArithmeticFactTransport
 ArithmeticFusedBinderAssembly ArithmeticFusedBinderOutputs ArithmeticHereditaryFunctionality ArithmeticHereditaryFunctionLeaves
 ArithmeticSupportedLiftResult ArithmeticLiftedEnvironmentSyntax ArithmeticFusedCompactVariableOrigin ArithmeticNeutralLiteralEndpoint
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureBinderExecution ArithmeticFusedFutureBinderInputs ArithmeticFusedFutureApplicationInputs
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedLeaves.
Module ArithmeticFusedFutureApplicationOutputs.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries
 ArithmeticFusedFutureApplicationInputs.ArithmeticFusedFutureApplicationInputs.
Local Abbreviation point:=ArithmeticFusedFutureBinderExecution.point.
Local Abbreviation pmap:=ArithmeticFusedFutureBinderInputs.pmap.
Local Abbreviation d:=ArithmeticFusedFutureFrameEntries.depth.
Local Abbreviation dc:=ArithmeticFusedFutureFrameEntries.context.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Definition at_setup s v q i:=match i with Range=>ArithmeticFusedFutureBinderExecution.child s v q|_=>s end.
Definition at_frame s v (p:nat->term) Y H0 i:=match i with
 |Range=>ArithmeticFusedFutureBinderExecution.after s v (p 0) Y H0|_=>v end.
Definition output s v p q Y H0 i u V:=point (at_setup s v q i) (at_frame s v p Y H0 i) (subject p i) (annotation p i) u V.
Definition target_type (p:nat->term) (u:child->term) i:=match i with
 |Domain=>unary TSort (p 5)|Range|Classifier=>unary TSort (p 7)
 |Function=>binary TPi (u Domain) (u Range)|Argument=>u Domain end.
Lemma output_ren s v p q Y H0 i u V f:rename_formula f (output s v p q Y H0 i u V)=
 output (move_setup f s) (move_frame f v) (pmap f p) (pmap f q) (rename_term f Y) (rename_term f H0) i (rename_term f u) (rename_term f V).
Proof.
 unfold output;rewrite ArithmeticFusedFutureBinderExecution.point_ren,subject_ren,annotation_ren.
 destruct i;[reflexivity| |reflexivity|reflexivity|reflexivity].
 cbn [at_setup at_frame].
 rewrite ArithmeticFusedFutureBinderExecution.child_ren,ArithmeticFusedFutureBinderExecution.after_ren;reflexivity.
Qed.
Section Outputs.
Variables (G:list formula) (s:setup) (v:ArithmeticFusedFutureFrameEntries.frame) (p q:nat->term) (H0:term) (u V:child->term)
 (model:derives G (conditions (interpretation s)))
 (shift:derives G (ArithmeticSupportedLiftResult.shifted (interpretation s) (env v) H0))
 (outputs:forall i,derives G (output s v p q (u Domain) H0 i (u i) (V i))).
Local Abbreviation N:=(interpretation s).
Definition classifier_value i:derives G (Eq (target_type p u i) (V i)).
Proof.
 destruct i.
 - eapply (ArithmeticHereditaryFunctionLeaves.sort_value G (ArithmeticFusedBinderAssembly.worker N) (Succ Zero) (d v) (env v) (p 5) (V Domain));
   [exact (ArithmeticFusedBinderAssembly.functional _ _ model)|field (and_left _ _ _ (and_left _ _ _ (outputs Domain)))].
 - eapply (ArithmeticHereditaryFunctionLeaves.sort_value G (ArithmeticFusedBinderAssembly.worker N) (Succ Zero) (Succ (d v)) (ArithmeticLiftedEnvironmentSyntax.lifted H0) (p 7) (V Range));
   [exact (ArithmeticFusedBinderAssembly.functional _ _ model)|field (and_left _ _ _ (and_left _ _ _ (outputs Range)))].
 - eapply (ArithmeticFusedBinderOutputs.binder G N false (Succ Zero) (d v) (env v) (p 0) (p 1) (u Domain) (u Range) H0 (V Function));
   [exact model|field (and_left _ _ _ (and_left _ _ _ (outputs Domain)))|exact shift|
    field (and_left _ _ _ (and_left _ _ _ (outputs Range)))|field (and_left _ _ _ (and_left _ _ _ (outputs Function)))].
 - eapply (ArithmeticHereditaryFunctionality.replace_unique G (ArithmeticFusedBinderAssembly.worker N) (Succ Zero) (d v) (env v) (p 0) (u Domain) (V Argument));
   [exact (ArithmeticFusedBinderAssembly.functional _ _ model)|field (and_left _ _ _ (and_left _ _ _ (outputs Domain)))|
    field (and_left _ _ _ (and_left _ _ _ (outputs Argument)))].
 - eapply (ArithmeticHereditaryFunctionLeaves.sort_value G (ArithmeticFusedBinderAssembly.worker N) (Succ Zero) (d v) (env v) (p 7) (V Classifier));
   [exact (ArithmeticFusedBinderAssembly.functional _ _ model)|field (and_left _ _ _ (and_left _ _ _ (outputs Classifier)))].
Defined.
Definition typed i:derives G (ArithmeticFusedCompactVariableOrigin.typed N
 (d (at_frame s v p (u Domain) H0 i)) (dc (at_frame s v p (u Domain) H0 i)) (u i) (target_type p u i)).
Proof.
 assert (raw:derives G (typing N (d (at_frame s v p (u Domain) H0 i))
  (dc (at_frame s v p (u Domain) H0 i)) (u i) (V i))).
 { destruct i;first [field (and_left _ _ _ (and_left _ _ _ (outputs Domain)))|
   field (and_left _ _ _ (and_left _ _ _ (outputs Range)))|
   field (and_left _ _ _ (and_left _ _ _ (outputs Function)))|
   field (and_left _ _ _ (and_left _ _ _ (outputs Argument)))|
   field (and_left _ _ _ (and_left _ _ _ (outputs Classifier)))]. }
 apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact raw].
   do 3 (split;[apply eq_reflexivity|]);split;[apply symmetry;exact (classifier_value i)|exact tt].
 - destruct i;first [field (and_left _ _ _ (and_left _ _ _ (outputs Domain)))|
   field (and_left _ _ _ (and_left _ _ _ (outputs Range)))|
   field (and_left _ _ _ (and_left _ _ _ (outputs Function)))|
   field (and_left _ _ _ (and_left _ _ _ (outputs Argument)))|
   field (and_left _ _ _ (and_left _ _ _ (outputs Classifier)))].
Defined.
Definition children:derives G (ArithmeticNeutralLiteralEndpoint.smaller N (d v) (dc v)
 (u Function) (u Argument) (u Domain) (u Range) (u Classifier) (p 5) (p 7)).
Proof.
 apply and_intro;[exact (typed Function)|apply and_intro;[exact (typed Argument)|]].
 apply and_intro;[exact (typed Domain)|apply and_intro;[exact (typed Range)|exact (typed Classifier)]].
Defined.
Definition guarded i:derives G (ArithmeticFusedFutureGuardedWorld.all
 (ArithmeticFusedFutureGuardedFrame.worlds (at_setup s v q i) (at_frame s v p (u Domain) H0 i))
 (d (at_frame s v p (u Domain) H0 i)) (dc (at_frame s v p (u Domain) H0 i)) (u i) (target_type p u i)).
Proof. eapply ArithmeticFusedFutureGuardedLeaves.values;
 [apply eq_reflexivity|apply symmetry;exact (classifier_value i)|exact (and_right _ _ _ (outputs i))]. Defined.
End Outputs.
End ArithmeticFusedFutureApplicationOutputs.
Print Assumptions ArithmeticFusedFutureApplicationOutputs.children.
Print Assumptions ArithmeticFusedFutureApplicationOutputs.guarded.
