(** The numerical state and actual prefix bounds used by the joint induction.
    The bounded binder result retains the SAME four constructed model witnesses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticJointWorkerState ArithmeticBinderPrefixes
 ArithmeticJointWorkerData ArithmeticJointWorkerDataGuards ArithmeticSupportedLiftInstances ArithmeticSupportedLiftActions
 ArithmeticSupportedLiftModelResult ArithmeticBoundedWorkerLimitActions ArithmeticTreeCodes.
Module ArithmeticJointFrameSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Definition frame P Q N B b h i L C m Cb n Db d k E l F:=And
 (ArithmeticJointWorkerState.state N B b h i L C)
 (And (Le d i) (And (Le E C) (And (Le F C)
 (ArithmeticBinderPrefixes.state P Q m Cb n Db d k E l F)))).
Lemma frame_bounded P Q N B b h i L C m Cb n Db d k E l F :
 bounded (frame P Q N B b h i L C m Cb n Db d k E l F).
Proof. unfold frame;apply bounded_and;[apply ArithmeticJointWorkerState.state_bounded|].
 do 3 (apply bounded_and;[constructor|]);apply ArithmeticBinderPrefixes.state_bounded. Qed.
Lemma frame_rename P Q N B b h i L C m Cb n Db d k E l F f : rename_formula f (frame P Q N B b h i L C m Cb n Db d k E l F)=frame (ArithmeticTypingOffsetParameters.rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q) (ArithmeticHereditaryNormalSetup.rename_parameters f N) (rename_term f B) (rename_term f b) (rename_term f h) (rename_term f i) (rename_term f L) (rename_term f C) (rename_term f m) (rename_term f Cb) (rename_term f n) (rename_term f Db) (rename_term f d) (rename_term f k) (rename_term f E) (rename_term f l) (rename_term f F).
Proof. unfold frame;cbn [rename_formula];rewrite ArithmeticJointWorkerState.state_rename,ArithmeticBinderPrefixes.state_rename;reflexivity. Qed.
Section Mode.
Variable retained:bool.
Definition point_for B b h i S P Q N L C r m Cb n Db d k E l F A T Z Rk Nk Tk Ek:=And
 (frame P Q (ArithmeticSupportedLiftInstances.output N L C (fun j=>match j with 0=>Rk|1=>Nk|2=>Tk|_=>Ek end))
 B b h (Succ i) (ArithmeticJointWorkerData.logarithm L) (ArithmeticJointWorkerData.next_data N L C)
 m Cb n Db (Succ d) (Succ k) (binary GExtend E A) (Succ l) (binary GExtend F T))
 ((ArithmeticSupportedLiftModelResult.point_for retained) S P Q N L C r m Cb n Db d k E l F A T Z Rk Nk Tk Ek).
Lemma point_bounded_for B b h i S P Q N L C r m Cb n Db d k E l F A T Z Rk Nk Tk Ek :
 bounded (point_for B b h i S P Q N L C r m Cb n Db d k E l F A T Z Rk Nk Tk Ek).
Proof. apply bounded_and;[apply frame_bounded|apply (ArithmeticSupportedLiftModelResult.point_bounded_for retained)]. Qed.
Definition package_for M B b h i S P Q N L C r m Cb n Db d k E l F A T Z:=exists_block 4 M
 (point_for (up 4 B) (up 4 b) (up 4 h) (up 4 i) (ArithmeticHereditaryNormalSetup.up_parameters 4 S) (ArithmeticTypingOffsetParameters.up_parameters 4 P) (ArithmeticTypingOffsetParameters.up_parameters 4 Q) (ArithmeticHereditaryNormalSetup.up_parameters 4 N) (up 4 L) (up 4 C) (up 4 r) (up 4 m) (up 4 Cb) (up 4 n) (up 4 Db) (up 4 d) (up 4 k) (up 4 E) (up 4 l) (up 4 F) (up 4 A) (up 4 T) (up 4 Z) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma package_bounded_for M B b h i S P Q N L C r m Cb n Db d k E l F A T Z :
 bounded (package_for M B b h i S P Q N L C r m Cb n Db d k E l F A T Z).
Proof. apply exists_bounded,point_bounded_for. Qed.
End Mode.
Definition point B b h i S P Q N L C r m Cb n Db d k E l F A T Z Rk Nk Tk Ek:=And
 (frame P Q (ArithmeticSupportedLiftInstances.output N L C (fun j=>match j with 0=>Rk|1=>Nk|2=>Tk|_=>Ek end))
 B b h (Succ i) (ArithmeticJointWorkerData.logarithm L) (ArithmeticJointWorkerData.next_data N L C)
 m Cb n Db (Succ d) (Succ k) (binary GExtend E A) (Succ l) (binary GExtend F T))
 (ArithmeticSupportedLiftModelResult.point S P Q N L C r m Cb n Db d k E l F A T Z Rk Nk Tk Ek).
Definition point_bounded := point_bounded_for false.
Definition package M B b h i S P Q N L C r m Cb n Db d k E l F A T Z:=exists_block 4 M
 (point (up 4 B) (up 4 b) (up 4 h) (up 4 i) (ArithmeticHereditaryNormalSetup.up_parameters 4 S) (ArithmeticTypingOffsetParameters.up_parameters 4 P) (ArithmeticTypingOffsetParameters.up_parameters 4 Q) (ArithmeticHereditaryNormalSetup.up_parameters 4 N) (up 4 L) (up 4 C) (up 4 r) (up 4 m) (up 4 Cb) (up 4 n) (up 4 Db) (up 4 d) (up 4 k) (up 4 E) (up 4 l) (up 4 F) (up 4 A) (up 4 T) (up 4 Z) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition package_bounded := package_bounded_for false.
End ArithmeticJointFrameSyntax.
Print Assumptions ArithmeticJointFrameSyntax.frame_bounded.
Print Assumptions ArithmeticJointFrameSyntax.package_bounded.
