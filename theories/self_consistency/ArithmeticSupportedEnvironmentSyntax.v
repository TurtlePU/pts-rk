(** Supported environments retain fixed source classifiers and destination
    typing origins through the same actual worker lookup/replacement witnesses.
    Source and destination prefix bases remain separate. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticPrefixTypingSupport ArithmeticTypingSupportSelection ArithmeticPrefixClassifierSyntax.
Module ArithmeticSupportedEnvironmentSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticWitnessAssignments.ArithmeticWitnessAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Section Mode.
Variable retained:bool.
Definition value_for P Q N L r m C n D d l F Z i A u V:=And (ArithmeticTypedEnvironmentSyntax.get N Z i u)
 (And (ArithmeticTypedEnvironmentSyntax.replaced N r l Z A V)
  (And ((ArithmeticTypingSupportSelection.support retained) Q L n D d l F u V)
   (Imp (ArithmeticTypedEnvironmentSyntax.lambda u) (ArithmeticPrefixClassifierSyntax.entry P r m C d A)))).
Definition witness_for P Q N L r m C n D d l F Z i A:=exists_block 2 L
 (value_for (ArithmeticTypingOffsetParameters.up_parameters 2 P) (ArithmeticTypingOffsetParameters.up_parameters 2 Q)
  (ArithmeticHereditaryNormalSetup.up_parameters 2 N) (up 2 L) (up 2 r) (up 2 m) (up 2 C) (up 2 n) (up 2 D)
  (up 2 d) (up 2 l) (up 2 F) (up 2 Z) (up 2 i) (up 2 A) (Var 1) (Var 0)).
Definition point_for S P Q N L r m C n D d k E l F Z i A:=Imp (Le (Succ i) k)
 (Imp (ArithmeticTypedEnvironmentSyntax.lookup S E i A) (witness_for P Q N L r m C n D d l F Z i A)).
Definition entries_for S P Q N L r m C n D d k E l F Z:=alls 2 (ArithmeticHereditaryNormalSetup.syntax_bound S)
 (point_for (ArithmeticHereditaryNormalSetup.up_parameters 2 S)
  (ArithmeticTypingOffsetParameters.up_parameters 2 P) (ArithmeticTypingOffsetParameters.up_parameters 2 Q)
  (ArithmeticHereditaryNormalSetup.up_parameters 2 N) (up 2 L) (up 2 r) (up 2 m) (up 2 C) (up 2 n) (up 2 D)
  (up 2 d) (up 2 k) (up 2 E) (up 2 l) (up 2 F) (up 2 Z) (Var 1) (Var 0)).
Definition environment_for S P Q N L r m C n D d k E l F Z:=And (ArithmeticTypedEnvironmentSyntax.scoped N l k Z)
 (And (ArithmeticHereditaryNormalSyntax.environment N l Z) (entries_for S P Q N L r m C n D d k E l F Z)).
Lemma value_bounded_for P Q N L r m C n D d l F Z i A u V : bounded (value_for P Q N L r m C n D d l F Z i A u V).
Proof. unfold value_for;apply bounded_and;[apply ArithmeticTypedEnvironmentSyntax.get_bounded|apply bounded_and;[apply ArithmeticTypedEnvironmentSyntax.replaced_bounded|apply bounded_and;[apply (ArithmeticTypingSupportSelection.support_bounded retained)|apply bounded_imp;[apply ArithmeticTypedEnvironmentSyntax.lambda_bounded|apply ArithmeticPrefixClassifierSyntax.entry_bounded]]]]. Qed.
Lemma witness_bounded_for P Q N L r m C n D d l F Z i A : bounded (witness_for P Q N L r m C n D d l F Z i A).
Proof. apply exists_bounded,value_bounded_for. Qed.
Lemma point_bounded_for S P Q N L r m C n D d k E l F Z i A : bounded (point_for S P Q N L r m C n D d k E l F Z i A).
Proof. unfold point_for;apply bounded_imp;[constructor|apply bounded_imp;[apply ArithmeticTypedEnvironmentSyntax.lookup_bounded|apply witness_bounded_for]]. Qed.
Lemma entries_bounded_for S P Q N L r m C n D d k E l F Z : bounded (entries_for S P Q N L r m C n D d k E l F Z).
Proof. apply alls_bounded,point_bounded_for. Qed.
Lemma environment_bounded_for S P Q N L r m C n D d k E l F Z : bounded (environment_for S P Q N L r m C n D d k E l F Z).
Proof. unfold environment_for;apply bounded_and;[apply ArithmeticTypedEnvironmentSyntax.scoped_bounded|apply bounded_and;[apply ArithmeticHereditaryNormalSyntax.environment_bounded|apply entries_bounded_for]]. Qed.
Lemma value_rename_for P Q N L r m C n D d l F Z i A u V f : rename_formula f (value_for P Q N L r m C n D d l F Z i A u V)=value_for (ArithmeticTypingOffsetParameters.rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q) (ArithmeticHereditaryNormalSetup.rename_parameters f N) (rename_term f L) (rename_term f r) (rename_term f m) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f d) (rename_term f l) (rename_term f F) (rename_term f Z) (rename_term f i) (rename_term f A) (rename_term f u) (rename_term f V).
Proof. unfold value_for;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.get_rename,ArithmeticTypedEnvironmentSyntax.replaced_rename,(ArithmeticTypingSupportSelection.support_rename retained),ArithmeticTypedEnvironmentSyntax.lambda_rename,ArithmeticPrefixClassifierSyntax.entry_rename;reflexivity. Qed.
Lemma witness_rename_for P Q N L r m C n D d l F Z i A f : rename_formula f (witness_for P Q N L r m C n D d l F Z i A)=witness_for (ArithmeticTypingOffsetParameters.rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q) (ArithmeticHereditaryNormalSetup.rename_parameters f N) (rename_term f L) (rename_term f r) (rename_term f m) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f d) (rename_term f l) (rename_term f F) (rename_term f Z) (rename_term f i) (rename_term f A).
Proof. unfold witness_for;rewrite block_rename,value_rename_for,!ArithmeticTypingOffsetParameters.up_parameters_rename,!ArithmeticHereditaryNormalSetup.up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_rename_for S P Q N L r m C n D d k E l F Z i A f : rename_formula f (point_for S P Q N L r m C n D d k E l F Z i A)=point_for (ArithmeticHereditaryNormalSetup.rename_parameters f S) (ArithmeticTypingOffsetParameters.rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q) (ArithmeticHereditaryNormalSetup.rename_parameters f N) (rename_term f L) (rename_term f r) (rename_term f m) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f d) (rename_term f k) (rename_term f E) (rename_term f l) (rename_term f F) (rename_term f Z) (rename_term f i) (rename_term f A).
Proof. unfold point_for;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lookup_rename,witness_rename_for;reflexivity. Qed.
Lemma entries_rename_for S P Q N L r m C n D d k E l F Z f : rename_formula f (entries_for S P Q N L r m C n D d k E l F Z)=entries_for (ArithmeticHereditaryNormalSetup.rename_parameters f S) (ArithmeticTypingOffsetParameters.rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q) (ArithmeticHereditaryNormalSetup.rename_parameters f N) (rename_term f L) (rename_term f r) (rename_term f m) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f d) (rename_term f k) (rename_term f E) (rename_term f l) (rename_term f F) (rename_term f Z).
Proof. unfold entries_for;rewrite all_block_rename,point_rename_for,!ArithmeticTypingOffsetParameters.up_parameters_rename,!ArithmeticHereditaryNormalSetup.up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma environment_rename_for S P Q N L r m C n D d k E l F Z f : rename_formula f (environment_for S P Q N L r m C n D d k E l F Z)=environment_for (ArithmeticHereditaryNormalSetup.rename_parameters f S) (ArithmeticTypingOffsetParameters.rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q) (ArithmeticHereditaryNormalSetup.rename_parameters f N) (rename_term f L) (rename_term f r) (rename_term f m) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f d) (rename_term f k) (rename_term f E) (rename_term f l) (rename_term f F) (rename_term f Z).
Proof. unfold environment_for;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.scoped_rename,ArithmeticHereditaryNormalSyntax.environment_rename,entries_rename_for;reflexivity. Qed.
Lemma value_subst_for P Q N L r m C n D d l F Z i A u V f : subst_formula f (value_for P Q N L r m C n D d l F Z i A u V)=value_for (ArithmeticTypingOffsetParameters.subst_parameters f P) (ArithmeticTypingOffsetParameters.subst_parameters f Q) (ArithmeticHereditaryNormalSetup.subst_parameters f N) (subst_term f L) (subst_term f r) (subst_term f m) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f d) (subst_term f l) (subst_term f F) (subst_term f Z) (subst_term f i) (subst_term f A) (subst_term f u) (subst_term f V).
Proof. unfold value_for;cbn [subst_formula];rewrite ArithmeticTypedEnvironmentSyntax.get_subst,ArithmeticTypedEnvironmentSyntax.replaced_subst,(ArithmeticTypingSupportSelection.support_subst retained),ArithmeticTypedEnvironmentSyntax.lambda_subst,ArithmeticPrefixClassifierSyntax.entry_subst;reflexivity. Qed.
Lemma witness_subst_for P Q N L r m C n D d l F Z i A f : subst_formula f (witness_for P Q N L r m C n D d l F Z i A)=witness_for (ArithmeticTypingOffsetParameters.subst_parameters f P) (ArithmeticTypingOffsetParameters.subst_parameters f Q) (ArithmeticHereditaryNormalSetup.subst_parameters f N) (subst_term f L) (subst_term f r) (subst_term f m) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f d) (subst_term f l) (subst_term f F) (subst_term f Z) (subst_term f i) (subst_term f A).
Proof. unfold witness_for;rewrite ArithmeticGroundHornSyntax.block_subst,value_subst_for,!ArithmeticTypingOffsetParameters.up_parameters_subst,!ArithmeticHereditaryNormalSetup.up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma point_subst_for S P Q N L r m C n D d k E l F Z i A f : subst_formula f (point_for S P Q N L r m C n D d k E l F Z i A)=point_for (ArithmeticHereditaryNormalSetup.subst_parameters f S) (ArithmeticTypingOffsetParameters.subst_parameters f P) (ArithmeticTypingOffsetParameters.subst_parameters f Q) (ArithmeticHereditaryNormalSetup.subst_parameters f N) (subst_term f L) (subst_term f r) (subst_term f m) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f d) (subst_term f k) (subst_term f E) (subst_term f l) (subst_term f F) (subst_term f Z) (subst_term f i) (subst_term f A).
Proof. unfold point_for;cbn [subst_formula];rewrite ArithmeticTypedEnvironmentSyntax.lookup_subst,witness_subst_for;reflexivity. Qed.
Lemma entries_subst_for S P Q N L r m C n D d k E l F Z f : subst_formula f (entries_for S P Q N L r m C n D d k E l F Z)=entries_for (ArithmeticHereditaryNormalSetup.subst_parameters f S) (ArithmeticTypingOffsetParameters.subst_parameters f P) (ArithmeticTypingOffsetParameters.subst_parameters f Q) (ArithmeticHereditaryNormalSetup.subst_parameters f N) (subst_term f L) (subst_term f r) (subst_term f m) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f d) (subst_term f k) (subst_term f E) (subst_term f l) (subst_term f F) (subst_term f Z).
Proof. unfold entries_for;rewrite ArithmeticUniversalBlocks.block_subst,point_subst_for,!ArithmeticTypingOffsetParameters.up_parameters_subst,!ArithmeticHereditaryNormalSetup.up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma environment_subst_for S P Q N L r m C n D d k E l F Z f : subst_formula f (environment_for S P Q N L r m C n D d k E l F Z)=environment_for (ArithmeticHereditaryNormalSetup.subst_parameters f S) (ArithmeticTypingOffsetParameters.subst_parameters f P) (ArithmeticTypingOffsetParameters.subst_parameters f Q) (ArithmeticHereditaryNormalSetup.subst_parameters f N) (subst_term f L) (subst_term f r) (subst_term f m) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f d) (subst_term f k) (subst_term f E) (subst_term f l) (subst_term f F) (subst_term f Z).
Proof. unfold environment_for;cbn [subst_formula];rewrite ArithmeticTypedEnvironmentSyntax.scoped_subst,ArithmeticHereditaryNormalSyntax.environment_subst,entries_subst_for;reflexivity. Qed.
Definition witness_intro_for G P Q N L r m C n D d l F Z i A u V
 (HU:derives G (Le u L)) (HV:derives G (Le V L))
 (HE:derives G (value_for P Q N L r m C n D d l F Z i A u V)) :
 derives G (witness_for P Q N L r m C n D d l F Z i A).
Proof.
 unfold witness_for;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>V|_=>u end)).
 - intros [|[|z]] H;try lia;assumption.
 - rewrite value_subst_for,!ArithmeticTypingOffsetParameters.parameters_assign,
    ArithmeticHereditaryNormalSetup.parameters_assign,!assign_up;cbn [subst_term];exact HE.
Defined.
Definition use_entries_for G S P Q N L r m C n D d k E l F Z i A
 (HE:derives G (entries_for S P Q N L r m C n D d k E l F Z))
 (HK:derives G (Le (Succ i) k)) (HL:derives G (ArithmeticTypedEnvironmentSyntax.lookup S E i A)) :
 derives G (witness_for P Q N L r m C n D d l F Z i A).
Proof.
 pose (a:=fun z=>match z with 0=>A|_=>i end).
 assert (HA:forall z,z<2->derives G (Le (a z) (ArithmeticHereditaryNormalSetup.syntax_bound S))).
 { intros [|[|z]] Hz;try lia;unfold a;apply reflects;
   [exact (field_bound G _ _ Lookup [E;i;A] 2 HL)|exact (field_bound G _ _ Lookup [E;i;A] 1 HL)]. }
 pose proof (assigned 2 G (ArithmeticHereditaryNormalSetup.syntax_bound S) _ a HA HE) as H;
 rewrite point_subst_for,!ArithmeticTypingOffsetParameters.parameters_assign,
  !ArithmeticHereditaryNormalSetup.parameters_assign,!assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ H HK) HL).
Defined.
End Mode.
Definition value P Q N L r m C n D d l F Z i A u V:=And (ArithmeticTypedEnvironmentSyntax.get N Z i u)
 (And (ArithmeticTypedEnvironmentSyntax.replaced N r l Z A V)
  (And (ArithmeticPrefixTypingSupport.support Q L n D d l F u V)
   (Imp (ArithmeticTypedEnvironmentSyntax.lambda u) (ArithmeticPrefixClassifierSyntax.entry P r m C d A)))).
Definition witness P Q N L r m C n D d l F Z i A:=exists_block 2 L
 (value (ArithmeticTypingOffsetParameters.up_parameters 2 P) (ArithmeticTypingOffsetParameters.up_parameters 2 Q)
  (ArithmeticHereditaryNormalSetup.up_parameters 2 N) (up 2 L) (up 2 r) (up 2 m) (up 2 C) (up 2 n) (up 2 D)
  (up 2 d) (up 2 l) (up 2 F) (up 2 Z) (up 2 i) (up 2 A) (Var 1) (Var 0)).
Definition point S P Q N L r m C n D d k E l F Z i A:=Imp (Le (Succ i) k)
 (Imp (ArithmeticTypedEnvironmentSyntax.lookup S E i A) (witness P Q N L r m C n D d l F Z i A)).
Definition entries S P Q N L r m C n D d k E l F Z:=alls 2 (ArithmeticHereditaryNormalSetup.syntax_bound S)
 (point (ArithmeticHereditaryNormalSetup.up_parameters 2 S)
  (ArithmeticTypingOffsetParameters.up_parameters 2 P) (ArithmeticTypingOffsetParameters.up_parameters 2 Q)
  (ArithmeticHereditaryNormalSetup.up_parameters 2 N) (up 2 L) (up 2 r) (up 2 m) (up 2 C) (up 2 n) (up 2 D)
  (up 2 d) (up 2 k) (up 2 E) (up 2 l) (up 2 F) (up 2 Z) (Var 1) (Var 0)).
Definition environment S P Q N L r m C n D d k E l F Z:=And (ArithmeticTypedEnvironmentSyntax.scoped N l k Z)
 (And (ArithmeticHereditaryNormalSyntax.environment N l Z) (entries S P Q N L r m C n D d k E l F Z)).
Definition value_bounded := value_bounded_for false.
Definition witness_bounded := witness_bounded_for false.
Definition point_bounded := point_bounded_for false.
Definition entries_bounded := entries_bounded_for false.
Definition environment_bounded := environment_bounded_for false.
Definition value_rename := value_rename_for false.
Definition witness_rename := witness_rename_for false.
Definition point_rename := point_rename_for false.
Definition entries_rename := entries_rename_for false.
Definition environment_rename := environment_rename_for false.
Definition value_subst := value_subst_for false.
Definition witness_subst := witness_subst_for false.
Definition point_subst := point_subst_for false.
Definition entries_subst := entries_subst_for false.
Definition environment_subst := environment_subst_for false.
Definition witness_intro := witness_intro_for false.
Definition use_entries := use_entries_for false.
End ArithmeticSupportedEnvironmentSyntax.
Print Assumptions ArithmeticSupportedEnvironmentSyntax.witness_intro.
Print Assumptions ArithmeticSupportedEnvironmentSyntax.use_entries.
