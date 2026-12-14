(** Fixed original application fields and genuine observers for tracing
    application roots. Unused local witnesses have no effect on the route. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornModelSubstitution ArithmeticBoundedHornOperator ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticRankedRedexProgram ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticStampCopyProgram ArithmeticPositiveSyntax ArithmeticLeastModelSubstitution ArithmeticRelativeHornSyntax ArithmeticHornClosureLaws ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceCopyDescent ArithmeticRetainedRouteSyntax ArithmeticApplicationRouteSplitSyntax ArithmeticRankedOccurrenceInduction ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticApplicationRouteSplitSetup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticApplicationRouteSplitSyntax.ArithmeticApplicationRouteSplitSyntax.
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
Definition seed (p:fs):=And (funds p (p 12)(p 13))(And (ArithmeticLiftedPassConstructors.tables(pass p))(And (ArithmeticOccurrenceCopyDescent.models(box p))(And (Eq(p 15)(app(p 17)(p 18)))(And (Eq(p 16)(mark(p 21)(p 19)(p 20)))(And (tr(p 12)(p 14)(p 17)(p 19))(tr(p 12)(p 14)(p 18)(p 20))))))).
Local Ltac numeric:=unfold ArithmeticOccurrenceRouteBudget.whole,ArithmeticOccurrenceRoutes.query,ArithmeticOccurrenceRouteBudget.cells,mark;repeat first [rewrite ArithmeticCallSyntax.invoke_rename|rewrite ArithmeticCallSyntax.invoke_subst|rewrite ArithmeticCallSyntax.pair_rename|rewrite ArithmeticCallSyntax.pair_subst|rewrite ArithmeticOccurrenceRouteLive.width_ren|rewrite ArithmeticRetainedRouteSyntax.width_sub|progress cbn [map rename_term subst_term]];reflexivity.
Local Ltac unpack:=unfold seed,funds,ArithmeticOccurrenceRoutes.tables,ArithmeticOccurrenceRouteBudget.reserve,ArithmeticLiftedPassConstructors.tables,ArithmeticOccurrenceCopyDescent.models,tr.
Lemma seed_ren p f:rename_formula f (seed p)=seed (ren f p).
Proof. unpack;cbn [rename_formula];rewrite ArithmeticOccurrenceRoutes.model_ren,ArithmeticLiftedPassProgram.model_ren,ArithmeticCheckerFacts.model_rename,ArithmeticStampCopyProgram.model_rename,binary_rename;numeric. Qed.
Lemma seed_sub p f:subst_formula f (seed p)=seed (sub f p).
Proof. unpack;cbn [subst_formula];rewrite ArithmeticOccurrenceRoutes.model_sub,ArithmeticLiftedPassProgram.model_sub,ArithmeticHornModelSubstitution.original_model_subst,ArithmeticStampCopyProgram.model_subst,ArithmeticContextInsertionSyntax.binary_subst;numeric. Qed.
Lemma seed_ext p q (E:forall i,p i=q i):seed p=seed q.
Proof. unpack;unfold pass,box;repeat rewrite E;reflexivity. Qed.
Lemma seed_bounded p:bounded (seed p).
Proof.
 unpack;repeat first [apply bounded_and|apply bounded_eq|apply bounded_le].
 - apply ArithmeticLeastModelSubstitution.least_bounded;constructor;[apply ArithmeticRelativeHornSyntax.operator_bounded|constructor;apply ArithmeticRelativeHornSyntax.operator_bounded].
 - apply ArithmeticLeastModelSubstitution.least_bounded;constructor;apply ArithmeticRelativeHornSyntax.operator_bounded.
 - apply ArithmeticLeastModelSubstitution.least_bounded;apply ArithmeticBoundedHornOperator.operator_bounded.
 - apply ArithmeticLeastModelSubstitution.least_bounded;apply ArithmeticRelativeHornSyntax.operator_bounded.
Qed.
Definition setup:=ArithmeticRankedOccurrenceInduction.Motive (fun p _ _ _ _ _ _=>seed p)
 (fun _ _ _ _ _ _ _=>ltac:(apply seed_bounded))(fun p q d n t l g h E=>seed_ext p q E)(fun p d n t l g h f=>seed_ren p f)(fun p d n t l g h f=>seed_sub p f).
Local Ltac get A:=first [exact A|exact (and_left _ _ _ A)|let x:=constr:(and_right _ _ _ A) in get x].
Definition fields a b c d (i:nat):=match i with 0=>a|1=>b|2=>c|3=>d|_=>Zero end.
Definition keep G p d w n u a y v b c (E:derives G (Eq u (app y v)))(F:derives G (Eq a (mark (p 21)b c)))(L:derives G (live p (p 12)d w (p 14)(p 17)(p 19)n y b))(R:derives G (live p (p 12)d w (p 14)(p 18)(p 20)n v c)):derives G (output p d w n u a).
Proof. eapply (pack G false p d w n u a (fields y v b c));[|apply and_intro;[exact E|apply and_intro;[exact F|apply and_intro;assumption]]].
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ L))) as lt;pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ R))) as rt;intros [|[|[|[|i]]]] h;cbn in h;try lia;apply reflects;first [exact (ArithmeticCheckerFacts.field_bound G _ _ Tree _ 7 lt)|exact (ArithmeticCheckerFacts.field_bound G _ _ Tree _ 7 rt)|exact (ArithmeticCheckerFacts.field_bound G _ _ Tree _ 8 lt)|exact (ArithmeticCheckerFacts.field_bound G _ _ Tree _ 8 rt)].
Defined.
Theorem start G p (M:derives G (seed p)):derives G (output p Zero Zero (p 14)(p 15)(p 16)).
Proof. eapply keep;[get M|get M|eapply (ArithmeticOccurrenceRouteLive.start _ _ _ (p 13));[get M|get M]|eapply (ArithmeticOccurrenceRouteLive.start _ _ _ (p 13));[get M|get M]]. Qed.
End ArithmeticApplicationRouteSplitSetup.
Print Assumptions ArithmeticApplicationRouteSplitSetup.start.
