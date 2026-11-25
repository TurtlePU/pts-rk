(** Bounded EA induction over the original neutral subject. Both causes of a generated call use witnesses already present in the original finite tables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticParallelPassBounds ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticCapturedLowerEntry ArithmeticCapturedGeneratedHeads ArithmeticCapturedBinderRead ArithmeticCapturedBinderRows
 ArithmeticCapturedPairedBinders ArithmeticCapturedBinderSources ArithmeticCapturedLambdaTyping ArithmeticCapturedProductTyping ArithmeticCapturedBetaEndpoint ArithmeticTypedSourceTransfer.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePackets ArithmeticNormalizedFacts ArithmeticCapturedSelectedHead ArithmeticCapturedApplicationSubstitution ArithmeticCapturedApplicationRead ArithmeticCapturedWeakApplication ArithmeticNormalizedApplicationOrigin ArithmeticSelectedVariableClassifier ArithmeticSourceBetaApplicationParts ArithmeticJointBetaInputs.
From PTSrk.SelfConsistency Require Import ArithmeticTypedRankDescent ArithmeticTypedProductGrades ArithmeticTypedEnvironment ArithmeticFusedZeroHead ArithmeticTypedSourceTransfer ArithmeticFusedReturnedDescent.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks ArithmeticCallBounds ArithmeticContextInsertionSyntax ArithmeticGroundHornSyntax ArithmeticNeutralSpineGrade ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticUniversalBlocks ArithmeticBoundedQuantifierBlocks ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments ArithmeticDiscreteOrder ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds.
Module ArithmeticNeutralSpineInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation action:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation rf:=rename_formula.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation sub P k a b x:=(fact (syntax_table P)(Succ(syntax_bound P)) Substitute [k;a;b;x]).
Local Abbreviation weak P n t w u:=(ArithmeticNormalizedFacts.fact (normal_table P)(Succ(normal_bound P)) ArithmeticNormalizedProgram.WeakTarget [n;t;w;u]).
Local Abbreviation priced:=ArithmeticNeutralSpineGrade.priced.
Local Abbreviation block:=ArithmeticBoundedQuantifierBlocks.alls.
Local Abbreviation box P:=(Add (syntax_bound P)(normal_bound P)).
(** Original depth and context, substitution cutoff and operand, operand grade, and raw readback depth. *)
Definition input P (p:nat->term) t T x w y:=And (ty P (p 0)(p 1) t T)(And (nf P (p 0) t)(And (Not (lambda t))
 (And (sub P (p 2)(p 3) t x)(Or (Eq x(lam w y))(weak P (p 5) x w y))))).
Definition point P Q p t T x w y:=Imp (input P p t T x w y)(priced Q (p 4)(p 0)(p 1) T).
Definition at_code P Q p t:=block 4 (box P) (point (up_parameters 4 P)(up_parameters 4 Q)(act (fun i=>4+i) p)(up 4 t)(Var 3)(Var 2)(Var 1)(Var 0)).
Definition property P Q p:=at_code (rename_parameters S P)(rename_parameters S Q)(act S p)(Var 0).
Definition prior P Q p t:=before (property P Q p) t.
Lemma inp_ext P p q t T x w y (e:forall i,p i=q i):input P p t T x w y=input P q t T x w y.
Proof. unfold input;rewrite (e 0),(e 1),(e 2),(e 3),(e 5);reflexivity. Qed.
Lemma point_ext P Q p q t T x w y (e:forall i,p i=q i):point P Q p t T x w y=point P Q q t T x w y.
Proof. unfold point;rewrite (inp_ext P p q t T x w y e),(e 0),(e 1),(e 4);reflexivity. Qed.
Lemma inp_ren P p t T x w y f:rf f (input P p t T x w y)=input (rename_parameters f P)(act f p)(rn f t)(rn f T)(rn f x)(rn f w)(rn f y).
Proof. unfold input,Not;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticTypedEnvironmentSyntax.lambda_rename,fact_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma inp_sub P p t T x w y f:subst_formula f (input P p t T x w y)=input (subst_parameters f P)(action f p)(subst_term f t)(subst_term f T)(subst_term f x)(subst_term f w)(subst_term f y).
Proof. unfold input,Not,ArithmeticNormalizedFacts.fact;cbn [subst_formula];rewrite ArithmeticTypedEnvironmentSyntax.typing_subst,ArithmeticHereditaryNormalSyntax.normal_subst,ArithmeticTypedEnvironmentSyntax.lambda_subst,!fact_subst,ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma point_ren P Q p t T x w y f:rf f (point P Q p t T x w y)=point (rename_parameters f P)(rename_parameters f Q)(act f p)(rn f t)(rn f T)(rn f x)(rn f w)(rn f y).
Proof. unfold point;cbn [rename_formula];rewrite inp_ren,ArithmeticNeutralSpineGrade.priced_ren;reflexivity. Qed.
Lemma point_sub P Q p t T x w y f:subst_formula f (point P Q p t T x w y)=point (subst_parameters f P)(subst_parameters f Q)(action f p)(subst_term f t)(subst_term f T)(subst_term f x)(subst_term f w)(subst_term f y).
Proof. unfold point;cbn [subst_formula];rewrite inp_sub,ArithmeticNeutralSpineGrade.priced_sub;reflexivity. Qed.
Lemma at_ext P Q p q t (e:forall i,p i=q i):at_code P Q p t=at_code P Q q t.
Proof. unfold at_code;f_equal;apply point_ext;intro i;unfold act,ArithmeticSuperdevelopmentSubstitutionInduction.ren;rewrite e;reflexivity. Qed.
Lemma at_ren P Q p t f:rf f (at_code P Q p t)=at_code (rename_parameters f P)(rename_parameters f Q)(act f p)(rn f t).
Proof. unfold at_code;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,!up_parameters_rename,ArithmeticBoundedClauseSyntax.up_rename;f_equal;apply point_ext;intro i;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma at_sub P Q p t f:subst_formula f (at_code P Q p t)=at_code (subst_parameters f P)(subst_parameters f Q)(action f p)(subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,!up_parameters_subst,ArithmeticGroundHornSyntax.lifted_up;f_equal;apply point_ext;intro i;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma property_inst P Q p t:inst t (property P Q p)=at_code P Q p t.
Proof. unfold property,inst;rewrite at_sub,!parameters_inst;apply at_ext;intro i;apply ArithmeticEquality.instantiate_shift_term. Qed.
Lemma property_ren P Q p f:rf (lift_rename f)(property P Q p)=property (rename_parameters f P)(rename_parameters f Q)(act f p).
Proof. unfold property;rewrite at_ren,!parameters_shift;apply at_ext;intro i;apply ArithmeticFormulaActions.rename_shift. Qed.
Lemma prior_ren P Q p t f:rf f (prior P Q p t)=prior (rename_parameters f P)(rename_parameters f Q)(act f p)(rn f t).
Proof. unfold prior;rewrite before_rename,property_ren;reflexivity. Qed.
Lemma past_property P Q p:past (property P Q p)=prior (rename_parameters S P)(rename_parameters S Q)(act S p)(Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_ren;reflexivity. Qed.
Lemma at_bounded P Q p t:bounded (at_code P Q p t).
Proof. unfold at_code;apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold point,input,Not,priced,ArithmeticNeutralSpineGrade.priced;repeat first [apply ArithmeticTypedEnvironmentSyntax.typing_bounded|apply ArithmeticHereditaryNormalSyntax.normal_bounded|apply ArithmeticTypedEnvironmentSyntax.classified_bounded|apply ArithmeticTypedEnvironmentSyntax.lambda_bounded|apply ArithmeticCheckerFacts.fact_bounded|apply bounded_eq|apply bounded_bot|apply bounded_and|apply bounded_or|apply bounded_imp].
Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Definition vals T x w y i:=nth i [y;w;x;T] Zero.
Definition funds G P p t T x w y (H:derives G (input P p t T x w y)):forall i,i<4->derives G (Le (vals T x w y i)(box P)).
Proof.
 assert (tx:derives G (ty P (p 0)(p 1) t T)) by get H.
 assert (sx:derives G (sub P (p 2)(p 3) t x)) by get H.
 assert (txb:derives G (Le T (box P))) by (eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ _ 3 tx)|apply ArithmeticDigitBounds.extend_left]).
 assert (xb:derives G (Le x (box P))) by (eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ _ 3 sx)|apply ArithmeticAdditionCancellation.extend_right]).
 assert (wy:derives G (And (Le w(box P))(Le y(box P)))).
 { eapply or_elim;[get H| |].
   - apply and_intro;eapply transitive;[|apply under;exact xb| |apply under;exact xb];eapply right_equality;[apply symmetry;apply here|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|apply symmetry;apply here|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound].
   - apply and_intro;eapply transitive;[|apply ArithmeticDigitBounds.extend_left| |apply ArithmeticDigitBounds.extend_left];apply ArithmeticDiscreteOrder.reflects;[exact (field_bound _ _ _ _ _ 2 (here G (weak P (p 5) x w y)))|exact (field_bound _ _ _ _ _ 3 (here G (weak P (p 5) x w y)))]. }
 intros [|[|[|[|i]]]] hi;try lia;cbn [vals nth];first [get wy|assumption].
Qed.
Definition use_at G P Q p t T x w y (A:derives G (at_code P Q p t))(H:derives G (input P p t T x w y)):derives G (priced Q (p 4)(p 0)(p 1) T).
Proof.
 pose proof (ArithmeticUniversalBlocks.assigned 4 G (box P) _ (vals T x w y) (funds G P p t T x w y H) A) as r.
 rewrite point_sub,!parameters_assign,ArithmeticLocalAssignments.assign_up in r.
 rewrite (point_ext _ _ _ p _ _ _ _ _ (fun i=>ArithmeticLocalAssignments.assign_up 4 (vals T x w y)(p i))) in r.
 exact (imp_elim _ _ _ r H).
Qed.
Definition child G P Q p t u T x w y (A:derives G (prior P Q p t))(S0:derives G (Le (Succ u)t))(H:derives G (input P p u T x w y)):derives G (priced Q (p 4)(p 0)(p 1) T).
Proof. pose proof (ArithmeticPrefixRules.use_row G _ t u A S0) as line;rewrite property_inst in line;exact (use_at _ _ _ _ _ _ _ _ _ line H). Qed.
Definition step G P Q p:=forall J f P1 Q1 p1 t T x w y,move G J f->P1=rename_parameters f P->Q1=rename_parameters f Q->
 (forall i,p1 i=rn f(p i))->derives J (prior P1 Q1 p1 t)->derives J (input P1 p1 t T x w y)->derives J (priced Q1 (p1 4)(p1 0)(p1 1) T).
Theorem all G P Q p (s:step G P Q p):derives G (All (property P Q p)).
Proof.
 apply course_of_values;[apply at_bounded|];apply all_intro,imp_intro,ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 pose (c:=fun i=>4+i);pose (f:=fun i=>4+S i);pose (P1:=up_parameters 4 (rename_parameters S P));pose (Q1:=up_parameters 4 (rename_parameters S Q));pose (p1:=act c(act S p)).
 match goal with |-derives ?C _=>assert (m:move G C f) end.
 { intros X h;apply under;pose proof (renaming _ _ S h) as r;pose proof (ArithmeticBoundedQuantifierBlocks.push 4 (shift_term(box P)) _ _ (under _ (past(property P Q p)) _ r)) as rr;
   unfold ArithmeticQuantifierBlocks.raise in rr;rewrite ArithmeticDomainSyntax.rename_formula_comp in rr;exact rr. }
 eapply (s _ f P1 Q1 p1 (rn c(Var 0))(Var 3)(Var 2)(Var 1)(Var 0) m);[unfold P1,up_parameters;rewrite ArithmeticCapturedBetaEndpoint.model_comp;reflexivity|unfold Q1,up_parameters;rewrite ArithmeticCapturedBetaEndpoint.model_comp;reflexivity|intro i;unfold p1,act,ArithmeticSuperdevelopmentSubstitutionInduction.ren;rewrite ArithmeticEquality.rename_term_comp;reflexivity| |apply here].
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 (shift_term(box P)) _ _ (here (map shift_formula G)(past(property P Q p)))) as hp;unfold ArithmeticQuantifierBlocks.raise in hp;apply under.
 match goal with |-derives ?K _=>change (derives K (prior (rename_parameters c(rename_parameters S P))(rename_parameters c(rename_parameters S Q))(act c (act S p))(rn c(Var 0)))) end.
 rewrite <-prior_ren,<-past_property;exact hp.
Qed.
Theorem run G P Q p (s:step G P Q p) t T x w y (H:derives G (input P p t T x w y)):derives G (priced Q (p 4)(p 0)(p 1) T).
Proof. pose proof (all_elim G _ t (all G P Q p s)) as line;rewrite property_inst in line;exact (use_at _ _ _ _ _ _ _ _ _ line H). Qed.
End ArithmeticNeutralSpineInduction.
Print Assumptions ArithmeticNeutralSpineInduction.run.
