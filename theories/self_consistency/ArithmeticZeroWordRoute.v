(** A word with only sweep digits fixes the raw code and the complete stamp
    of any original zero-cap rank row. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticDigitBounds ArithmeticCheckerFacts ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticRelativeHornSyntax ArithmeticBoundedHornOperator ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticZeroCapPassIdentity ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassAgreementEffects ArithmeticStampCopyProgram ArithmeticOccurrenceRouteInduction ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRouteLive ArithmeticSingletonActionWord ArithmeticRetainedRouteSyntax ArithmeticRankedOccurrenceInduction ArithmeticFactTransport ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticZeroWordRoute.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation valid:=ArithmeticLiftedPassAgreementEffects.valid.
Local Abbreviation pass:=ArithmeticRetainedRouteSyntax.pass.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation ap:=ArithmeticOccurrenceRoutes.append.
Local Abbreviation code:=ArithmeticOccurrenceRoutes.code.
Local Abbreviation width:=ArithmeticOccurrenceRouteBudget.width.
Local Abbreviation ind:=ArithmeticRankedOccurrenceInduction.Motive.
Local Abbreviation head:=ArithmeticOccurrenceRouteInduction.head.
Local Ltac get A:=first [exact A|exact (and_left _ _ _ A)|let B:=constr:(and_right _ _ _ A) in get B].
Definition rank (p:fs) i:=p(17+i).
Definition seed (p:fs):=And (valid(pass p))(And (model_at(rank p))(entry(rank p) Zero (p 14)(p 15)(p 16)(p 21)(p 22))).
Definition fixed (p:fs) n u a:=And (Eq n(p 14))(And(Eq u(p 15))(Eq a(p 16))).
Definition action (p:fs)(d w n u a h:term):=Imp(Eq w Zero)(fixed p n u a).
Definition target:=ind action (fun p d w n u a h=>ltac:(unfold action,fixed;repeat constructor))
 (fun p q d w n u a h E=>ltac:(unfold action,fixed;repeat rewrite E;reflexivity))
 (fun p d w n u a h f=>eq_refl)(fun p d w n u a h f=>eq_refl).
Local Ltac open_seed:=unfold seed,valid,ArithmeticLiftedPassConstructors.tables,pass,rank,model_at,entry.
Definition setup:=ind (fun p _ _ _ _ _ _=>seed p)
 (fun p d w n u a h=>ltac:(open_seed;repeat first [apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticLeastModelSubstitution.least_bounded;first [apply ArithmeticRelativeHornSyntax.operator_bounded|apply ArithmeticBoundedHornOperator.operator_bounded|constructor;apply ArithmeticRelativeHornSyntax.operator_bounded]|apply bounded_and]))
 (fun p q d w n u a h E=>ltac:(open_seed;repeat rewrite E;reflexivity))
 (fun p d w n u a h f=>ltac:(open_seed;cbn [rename_formula];rewrite ArithmeticLiftedPassProgram.model_ren,ArithmeticCheckerFacts.model_rename,ArithmeticStampCopyProgram.model_rename,ArithmeticRankedRedexProgram.model_rename,ArithmeticRankedRedexProgram.fact_rename;reflexivity))
 (fun p d w n u a h f=>ltac:(open_seed;cbn [subst_formula];rewrite ArithmeticLiftedPassProgram.model_sub,ArithmeticHornModelSubstitution.original_model_subst,ArithmeticStampCopyProgram.model_subst,ArithmeticRankedRedexProgram.model_subst,ArithmeticRankedRedexProgram.fact_subst;reflexivity)).
Definition charged G b d w k x e:derives G (Le (Succ Zero)(ap b d w k x e)).
Proof. eapply (transitive G _ (Exp(Mul b d)));[apply ArithmeticDigitBounds.positive|eapply (transitive G _ (Mul(Exp(Mul b d))(code k x e)));[apply ArithmeticSingletonActionWord.lower,ArithmeticSuccessorDeductions.successor_monotone,zero|apply ArithmeticDigitBounds.extend_left]]. Defined.
Definition laws:ArithmeticOccurrenceRouteInduction.laws target setup.
Proof.
 constructor.
 - intros G p M;apply imp_intro;repeat first [apply and_intro|apply eq_reflexivity].
 - intros G p d w n u a u' a' M F H I O;apply imp_intro.
   pose proof (imp_elim _ _ _ (under _ _ _ I)(here _ _)) as prev.
   assert (V:derives _ (seen(pass p)(p 14)(p 15)(p 16)u' a')) by (eapply ArithmeticFactTransport.transport;[|apply under;exact O];repeat first [split|exact tt|apply eq_reflexivity|get prev]).
   pose proof (ArithmeticZeroCapPassIdentity.fixed _ (rank p)(pass p)(p 14)(p 15)(p 16)(p 21)(p 22)u' a' ltac:(apply under;get M) ltac:(apply under;get M) ltac:(apply under;get M) V) as r.
   apply and_intro;[get prev|exact r].
 - intros G p d w n u a k x e u' a' M F H I O;apply imp_intro,false_elim;eapply imp_elim;[apply (ArithmeticDiscreteOrder.successor_impossible _ Zero)|eapply right_equality;[apply here|apply charged]].
Defined.
Theorem stays G p d n u a (T:derives G (ArithmeticOccurrenceRoutes.tables p))(M:derives G (seed p))(F:derives G (Le d (p 13)))(O:derives G (head p d Zero n u a)):derives G (fixed p n u a).
Proof. eapply imp_elim;[exact (ArithmeticOccurrenceRouteInduction.run target setup laws G p d Zero n u a T M F O)|apply eq_reflexivity]. Qed.
End ArithmeticZeroWordRoute.
Print Assumptions ArithmeticZeroWordRoute.stays.
