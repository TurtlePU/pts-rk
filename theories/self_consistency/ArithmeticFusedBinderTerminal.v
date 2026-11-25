(** Interpret the actual shift witness from a constructed binder frame in
    the fixed terminal table used by both sibling replacement proofs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticSupportedLiftNumerics ArithmeticSupportedLiftResult
 ArithmeticSupportedLiftInstances ArithmeticJointWorkerState ArithmeticJointWorkerReserve ArithmeticJointWorkerData
 ArithmeticSupportedEnvironmentSyntax ArithmeticJointFrameSyntax ArithmeticJointFrameInterpretation
 ArithmeticLiftedEnvironmentSyntax ArithmeticJointEnvironment ArithmeticTypedModelSyntax ArithmeticFusedTerminalEnvironment.
Module ArithmeticFusedBinderTerminal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Section Child.
Variables (G:list formula) (S N:parameters) (B b h i L C Cs Rs Ns Ct Rt Nt:term)
 (p q:nat->term) (r m Cb n Db d k E l F A T Z Rk Nk Tk Ek Y W Rt' Mt' Kt' At':term).
Let V:=ArithmeticJointWorkerReserve.helper_limit B b h h.
Let D:=ArithmeticJointWorkerReserve.data_limit b h.
Let P:=ArithmeticSupportedLiftNumerics.selected Cs Rs Ns h V D p.
Let Q:=ArithmeticSupportedLiftNumerics.selected Ct Rt Nt h V D q.
Let U:=ArithmeticJointWorkerData.next_data N L C.
Let child:=ArithmeticSupportedLiftInstances.output N L C (fun j=>match j with 0=>Rk|1=>Nk|2=>Tk|_=>Ek end).
Let J:=ArithmeticTypedModelSyntax.instance W Rt' Mt' Kt' At'.
Hypothesis HF:derives G (ArithmeticJointFrameSyntax.point B b h i S P Q N L C r m Cb n Db d k E l F A T Z Rk Nk Tk Ek).
Hypothesis HY:derives G (ArithmeticSupportedLiftResult.point S P Q child U r m Cb n Db d k E l F A T Z Y).
Hypothesis MS:derives G (conditions S).
Hypothesis MJ:derives G (conditions J).
Hypothesis MP:derives G (ArithmeticTypingOffsetSetup.conditions P).
Hypothesis MQ:derives G (ArithmeticTypingOffsetSetup.conditions Q).
Hypothesis PS:derives G (Le (ArithmeticTypingOffsetParameters.out_bound P) (syntax_bound S)).
Hypothesis PN:derives G (Le (ArithmeticTypingOffsetParameters.out_aux_bound P) (normal_bound S)).
Hypothesis QS:derives G (Le (ArithmeticTypingOffsetParameters.out_bound Q) (syntax_bound J)).
Hypothesis QN:derives G (Le (ArithmeticTypingOffsetParameters.out_aux_bound Q) (normal_bound J)).
Hypothesis HJ:derives G (Le (ArithmeticFusedTerminalEnvironment.seed B b h) W).
Definition terminal : derives G (And (ArithmeticSupportedLiftResult.shifted J Z Y)
 (ArithmeticJointEnvironment.environment S J J U r (Succ k) (binary GExtend E A)
  (Succ l) (binary GExtend F T) (ArithmeticLiftedEnvironmentSyntax.lifted Y))).
Proof.
 pose proof (and_left _ _ _ HF) as FR.
 pose proof (and_left _ _ _ FR) as ST.
 pose proof (and_left _ _ _ (and_right _ _ _ HF)) as MC.
 pose proof (and_right _ _ _ HY) as ENV.
 assert (HC:derives G (Le U D)).
 { exact (ArithmeticJointWorkerReserve.field_limit G b (Succ i) h (ArithmeticJointWorkerData.logarithm L) U
   (and_left _ _ _ (and_right _ _ _ ST))
   (ArithmeticJointWorkerState.logarithm G child B b h (Succ i) (ArithmeticJointWorkerData.logarithm L) U ST)
   (ArithmeticJointWorkerState.context G child B b h (Succ i) (ArithmeticJointWorkerData.logarithm L) U ST)). }
 pose proof (ArithmeticJointFrameInterpretation.frame G S J child B b h (Succ i)
  (ArithmeticJointWorkerData.logarithm L) U Cs Rs Ns Ct Rt Nt p q m Cb n Db (Succ d)
  (Succ k) (binary GExtend E A) (Succ l) (binary GExtend F T) U r
  (ArithmeticLiftedEnvironmentSyntax.lifted Y) FR MS MJ MP MQ PS PN QS QN HC ENV) as IF.
 eapply (ArithmeticFusedTerminalEnvironment.lifted G S P Q child J);
 [exact MC|exact MJ|eapply ArithmeticFusedTerminalEnvironment.state_covers;[exact ST|exact HJ]|exact IF|exact HY].
Defined.
End Child.
End ArithmeticFusedBinderTerminal.
Print Assumptions ArithmeticFusedBinderTerminal.terminal.
