(** Construct an actual scoped Push-zero root in the prescribed worker.
    Its witness bound is separate from the destination carrier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticDomainDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments ArithmeticFiniteSetActions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryCarrier ArithmeticHereditaryConstructors
 ArithmeticBinaryConstructors ArithmeticIdentityModelSyntax ArithmeticIdentityEnvironmentSyntax ArithmeticElementaryIdentityModels
 ArithmeticVariableListBounds ArithmeticSingleEnvironmentBounds ArithmeticIdentityLogarithmicBounds.
Module ArithmeticBoundedBetaRoot.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition point W T n u E:=And (fact T (Succ W) (slot Push) [Zero;n;u;E])
 (fact T (Succ W) (slot EnvScope) [n;Succ n;E]).
Definition certificate C W T n u:=BEx (ArithmeticSingleEnvironmentBounds.extension C)
 (point (shift_term W) (shift_term T) (shift_term n) (shift_term u) (Var 0)).
Lemma point_bounded W T n u E : bounded (point W T n u E).
Proof. apply bounded_and;apply fact_bounded. Qed.
Lemma certificate_bounded C W T n u : bounded (certificate C W T n u).
Proof. apply bounded_ex,point_bounded. Qed.
Lemma point_rename W T n u E f : rename_formula f (point W T n u E)=point (rename_term f W) (rename_term f T) (rename_term f n) (rename_term f u) (rename_term f E).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma point_subst W T n u E f : subst_formula f (point W T n u E)=point (subst_term f W) (subst_term f T) (subst_term f n) (subst_term f u) (subst_term f E).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma certificate_rename C W T n u f : rename_formula f (certificate C W T n u)=certificate (rename_term f C) (rename_term f W) (rename_term f T) (rename_term f n) (rename_term f u).
Proof. unfold certificate,BEx;cbn [rename_formula];rewrite ?ArithmeticSingleEnvironmentBounds.extension_rename,point_rename,!rename_shift;reflexivity. Qed.
Lemma certificate_subst C W T n u f : subst_formula f (certificate C W T n u)=certificate (subst_term f C) (subst_term f W) (subst_term f T) (subst_term f n) (subst_term f u).
Proof. unfold certificate,BEx;cbn [subst_formula];rewrite point_subst,!lift_shift;reflexivity. Qed.
Definition introduce G C W T n u E
 (BE:derives G (Le E (ArithmeticSingleEnvironmentBounds.extension C)))
 (HP:derives G (point W T n u E)) : derives G (certificate C W T n u).
Proof.
 apply (ex_intro _ _ E);cbn [inst subst_formula subst_term replace_zero];rewrite point_subst;
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term;apply and_intro;assumption.
Defined.
Definition from_witness G K S H C B R W T n u E
 (MS:derives G (model K S (Succ K)))
 (MH:derives G (ArithmeticHereditaryFacts.model K S (Succ K) H (Succ K)))
 (MR:derives G (model B R (Succ B)))
 (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (KB:derives G (Le K B)) (KC:derives G (Le K C))
 (CW:derives G (Le (ArithmeticSingleEnvironmentBounds.limit C) W))
 (BU:derives G (Le u C)) (SU:derives G (fact R (Succ B) Scope [n;u]))
 (HI:derives G (fact H (Succ K) (slot Identity) [n;E]))
 (SE:derives G (fact H (Succ K) (slot EnvScope) [n;n;E])) : derives G (certificate C W T n u).
Proof.
 assert (KW:derives G (Le K W)) by
 (eapply transitive;[exact KC|eapply transitive;[apply ArithmeticSingleEnvironmentBounds.source_capacity|exact CW]]).
 assert (BN:derives G (Le n C)) by
 (eapply transitive;[apply reflects;exact (field_bound G H (Succ K) (slot Identity) [n;E] 0 HI)|exact KC]).
 assert (BE:derives G (Le E C)) by
 (eapply transitive;[apply reflects;exact (field_bound G H (Succ K) (slot Identity) [n;E] 1 HI)|exact KC]).
 assert (PI:derives G (fact T (Succ W) (slot Identity) [n;E])) by
 (eapply ArithmeticHereditaryCarrier.two_model_fact;[exact KW|exact KB|exact MS|exact MR|exact MH|exact MT|exact HI]).
 assert (PE:derives G (fact T (Succ W) (slot EnvScope) [n;n;E])) by
 (eapply ArithmeticHereditaryCarrier.two_model_fact;[exact KW|exact KB|exact MS|exact MR|exact MH|exact MT|exact SE]).
 eapply introduce;[apply ArithmeticSingleEnvironmentBounds.extension_bound;[exact BE|exact BU]|apply and_intro].
 - eapply ArithmeticHereditaryConstructors.push_zero;[exact MT|exact PI|
 exact (ArithmeticSingleEnvironmentBounds.push_bound G C W n u E BN BU BE CW)].
 - eapply ArithmeticHereditaryConstructors.scope_extension;[exact MT|exact PE|exact SU|
 exact (ArithmeticSingleEnvironmentBounds.scope_bound G C W n u E BN BU BE CW)].
Defined.
Definition from_identity G K S H C B R W T n u
 (MS:derives G (model K S (Succ K)))
 (MH:derives G (ArithmeticHereditaryFacts.model K S (Succ K) H (Succ K)))
 (MR:derives G (model B R (Succ B)))
 (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (KB:derives G (Le K B)) (KC:derives G (Le K C))
 (CW:derives G (Le (ArithmeticSingleEnvironmentBounds.limit C) W))
 (BU:derives G (Le u C)) (SU:derives G (fact R (Succ B) Scope [n;u]))
 (HI:derives G (ArithmeticIdentityEnvironmentSyntax.certificate K H n)) : derives G (certificate C W T n u).
Proof.
 pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite model_rename in PS.
 pose proof (renaming _ _ Datatypes.S MH) as PH;rewrite ArithmeticHereditaryFacts.model_rename in PH.
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
 pose proof (renaming _ _ Datatypes.S KB) as PK;cbn [rename_formula] in PK.
 pose proof (renaming _ _ Datatypes.S KC) as PC;cbn [rename_formula] in PC.
 pose proof (renaming _ _ Datatypes.S CW) as PW;cbn [rename_formula] in PW;rewrite ArithmeticSingleEnvironmentBounds.limit_rename in PW.
 pose proof (renaming _ _ Datatypes.S BU) as PB;cbn [rename_formula] in PB.
 pose proof (renaming _ _ Datatypes.S SU) as PU;rewrite fact_rename in PU;cbn [map rename_term] in PU.
 eapply ex_elim;[exact HI|];unfold shift_formula;rewrite certificate_rename.
 eapply from_witness;[relax PS|relax PH|relax PR|relax PT|relax PK|relax PC|relax PW|relax PB|relax PU|
 eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here].
Defined.
Definition construct G K C B R W T n u
 (MR:derives G (model B R (Succ B)))
 (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (KB:derives G (Le K B)) (KC:derives G (Le K C))
 (CW:derives G (Le (ArithmeticSingleEnvironmentBounds.limit C) W))
 (CI:derives G (Le (ArithmeticVariableListBounds.limit n) K))
 (BU:derives G (Le u C)) (SU:derives G (fact R (Succ B) Scope [n;u])) : derives G (certificate C W T n u).
Proof.
 pose proof (push 2 (capacity (Succ K)) G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 2 (capacity (Succ K)) G _ MT) as PT;unfold raise in PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
 pose proof (push 2 (capacity (Succ K)) G _ KB) as PK;unfold raise in PK;cbn [rename_formula] in PK.
 pose proof (push 2 (capacity (Succ K)) G _ KC) as PC;unfold raise in PC;cbn [rename_formula] in PC.
 pose proof (push 2 (capacity (Succ K)) G _ CW) as PW;unfold raise in PW;cbn [rename_formula] in PW;rewrite ArithmeticSingleEnvironmentBounds.limit_rename in PW.
 pose proof (push 2 (capacity (Succ K)) G _ BU) as PB;unfold raise in PB;cbn [rename_formula] in PB.
 pose proof (push 2 (capacity (Succ K)) G _ SU) as PU;unfold raise in PU;rewrite fact_rename in PU;cbn [map rename_term] in PU.
 pose proof (ArithmeticElementaryIdentityModels.construct G n K CI) as HX.
 unfold ArithmeticIdentityModelSyntax.package in HX;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HX];clear HX.
 unfold raise;rewrite certificate_rename.
 eapply from_identity;[eapply and_left;apply here|eapply and_left;eapply and_right;apply here|
 relax PR|relax PT|relax PK|relax PC|relax PW|relax PB|relax PU|do 2 eapply and_right;apply here].
Defined.
Definition small G B R W T n u L Z
 (MR:derives G (model B R (Succ B)))
 (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (KB:derives G (Le (Exp (ArithmeticIdentityLogarithmicBounds.logarithm L)) B))
 (CW:derives G (Le (ArithmeticSingleEnvironmentBounds.limit (Add (Exp (ArithmeticIdentityLogarithmicBounds.logarithm L)) Z)) W))
 (HN:derives G (Le (Exp n) L)) (BU:derives G (Le u Z))
 (SU:derives G (fact R (Succ B) Scope [n;u])) :
 derives G (certificate (Add (Exp (ArithmeticIdentityLogarithmicBounds.logarithm L)) Z) W T n u).
Proof.
 eapply construct;[exact MR|exact MT|exact KB|apply extend_right|exact CW|
 apply ArithmeticIdentityLogarithmicBounds.capacity;exact HN|eapply transitive;[exact BU|apply extend_left]|exact SU].
Defined.
End ArithmeticBoundedBetaRoot.
Print Assumptions ArithmeticBoundedBetaRoot.construct.
Print Assumptions ArithmeticBoundedBetaRoot.small.
