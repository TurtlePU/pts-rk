(** Common route, copy and lifted-pass observers, uniformly funded through a fixed horizon. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornModelSubstitution ArithmeticBoundedHornOperator ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticRankedRedexProgram ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticStampCopyProgram ArithmeticPositiveSyntax ArithmeticLeastModelSubstitution ArithmeticRelativeHornSyntax ArithmeticHornClosureLaws ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceCopyDescent ArithmeticRetainedRouteSyntax ArithmeticRankedOccurrenceInduction ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticOccurrenceRouteObservers.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation app:=(binary TApp).
Local Abbreviation mark:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation pass:=ArithmeticRetainedRouteSyntax.pass.
Local Abbreviation tr:=ArithmeticOccurrenceRouteLive.triple.
Local Abbreviation live:=ArithmeticOccurrenceRouteLive.live.
Local Abbreviation funds:=ArithmeticOccurrenceRouteLive.funds.
Local Abbreviation box:=ArithmeticOccurrenceRouteSteps.copy_tables.
Definition with_data (p:fs) X:=And (funds p (p 12)(p 13))(And (ArithmeticLiftedPassConstructors.tables(pass p))(And (ArithmeticOccurrenceCopyDescent.models(box p)) X)).
Local Ltac numeric:=unfold ArithmeticOccurrenceRouteBudget.whole,ArithmeticOccurrenceRoutes.query,ArithmeticOccurrenceRouteBudget.cells,mark;repeat first [rewrite ArithmeticCallSyntax.invoke_rename|rewrite ArithmeticCallSyntax.invoke_subst|rewrite ArithmeticCallSyntax.pair_rename|rewrite ArithmeticCallSyntax.pair_subst|rewrite ArithmeticOccurrenceRouteLive.width_ren|rewrite ArithmeticRetainedRouteSyntax.width_sub|progress cbn [map rename_term subst_term]];reflexivity.
Local Ltac unpack:=unfold with_data,funds,ArithmeticOccurrenceRoutes.tables,ArithmeticOccurrenceRouteBudget.reserve,ArithmeticLiftedPassConstructors.tables,ArithmeticOccurrenceCopyDescent.models,tr.
Lemma data_ren p X f:rename_formula f (with_data p X)=with_data (ren f p) (rename_formula f X).
Proof. unpack;cbn [rename_formula];rewrite ArithmeticOccurrenceRoutes.model_ren,ArithmeticLiftedPassProgram.model_ren,ArithmeticCheckerFacts.model_rename,ArithmeticStampCopyProgram.model_rename;numeric. Qed.
Lemma data_sub p X f:subst_formula f (with_data p X)=with_data (sub f p) (subst_formula f X).
Proof. unpack;cbn [subst_formula];rewrite ArithmeticOccurrenceRoutes.model_sub,ArithmeticLiftedPassProgram.model_sub,ArithmeticHornModelSubstitution.original_model_subst,ArithmeticStampCopyProgram.model_subst;numeric. Qed.
Lemma data_ext p q X (E:forall i,p i=q i):with_data p X=with_data q X.
Proof. unpack;unfold pass,box;repeat rewrite E;reflexivity. Qed.
Lemma data_bounded p X (H:bounded X):bounded (with_data p X).
Proof.
 unpack;repeat first [apply bounded_and|apply bounded_eq|apply bounded_le|exact H].
 - apply ArithmeticLeastModelSubstitution.least_bounded;constructor;[apply ArithmeticRelativeHornSyntax.operator_bounded|constructor;apply ArithmeticRelativeHornSyntax.operator_bounded].
 - apply ArithmeticLeastModelSubstitution.least_bounded;constructor;apply ArithmeticRelativeHornSyntax.operator_bounded.
 - apply ArithmeticLeastModelSubstitution.least_bounded;apply ArithmeticBoundedHornOperator.operator_bounded.
 - apply ArithmeticLeastModelSubstitution.least_bounded;apply ArithmeticRelativeHornSyntax.operator_bounded.
Qed.

Local Ltac get A:=first [exact A|exact (and_left _ _ _ A)|let x:=constr:(and_right _ _ _ A) in get x].
Definition room G p X (M:derives G (with_data p X)):derives G (Le(p 12)(p 0)).
Proof. eapply (ArithmeticOccurrenceRouteBudget.local G p (p 12)(p 13));[pose proof (and_left _ _ _ M) as funds0;get funds0|apply ArithmeticOccurrenceRouteBudget.small,reflexive]. Defined.
End ArithmeticOccurrenceRouteObservers.
Print Assumptions ArithmeticOccurrenceRouteObservers.room.
