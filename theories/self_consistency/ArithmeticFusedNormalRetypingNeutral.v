(** The residual neutral-application clause, stated as one bounded arithmetic
    formula. Every instance refers to the actual normalized input typing and
    to the strict-subterm induction hypothesis at that very application. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticFiniteChoiceSyntax
 ArithmeticInductionSyntax ArithmeticWorkerTransportSyntax ArithmeticBoundedClauseSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticClauseRenaming ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticFusedNormalRetyping ArithmeticFusedCompactVariableOrigin ArithmeticTypedSourcePackets
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticFusedSpineLength ArithmeticEnvironmentCodeBudget ArithmeticRawExponentBudget ArithmeticHereditaryNormalSyntax.
Module ArithmeticFusedNormalRetypingNeutral.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedNormalRetyping.ArithmeticFusedNormalRetyping.
Local Abbreviation ap:=(binary TApp).
Local Abbreviation natf:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation srt:=(unary TSort).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition clause S K w root r t n D c cv:=Imp (before (property S K w root r) t) (point S K w root r t n D c cv).
Lemma shifts P g:subst_parameters (lift_subst g) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (subst_parameters g P).
Proof. unfold subst_parameters,rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro z;apply ArithmeticDigitSubstitution.lift_shift. Qed.
Lemma property_sub S K w root r g:subst_formula (lift_subst g) (property S K w root r)=property (subst_parameters g S) (subst_parameters g K) (subst_term g w)
 (subst_term g root) (subst_term g r).
Proof. unfold property;rewrite row_sub,!shifts,!ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma clause_ren S K w root r t n D c cv f:rename_formula f (clause S K w root r t n D c cv)=clause (rename_parameters f S) (rename_parameters f K)
 (rename_term f w) (rename_term f root) (rename_term f r) (rename_term f t) (rename_term f n) (rename_term f D) (rename_term f c) (rename_term f cv).
Proof. unfold clause;cbn [rename_formula];rewrite prior_ren,point_ren;reflexivity. Qed.
Lemma clause_sub S K w root r t n D c cv f:subst_formula f (clause S K w root r t n D c cv)=clause (subst_parameters f S) (subst_parameters f K)
 (subst_term f w) (subst_term f root) (subst_term f r) (subst_term f t) (subst_term f n) (subst_term f D) (subst_term f c) (subst_term f cv).
Proof. unfold clause;cbn [subst_formula];rewrite ArithmeticFiniteChoiceSyntax.before_subst,property_sub,point_sub;reflexivity. Qed.
Definition congruence G S K w root r t s n D c cv (E:derives G (Eq t s)) (T:derives G (clause S K w root r t n D c cv)):
 derives G (clause S K w root r s n D c cv).
Proof. pose (A:=clause (rename_parameters Datatypes.S S) (rename_parameters Datatypes.S K) (shift_term w) (shift_term root) (shift_term r)
 (Var 0) (shift_term n) (shift_term D) (shift_term c) (shift_term cv)).
 assert (PA:forall u,inst u A=clause S K w root r u n D c cv) by
 (intro u;unfold inst,A;rewrite clause_sub,!parameters_inst,!instantiate_shift_term;reflexivity).
 rewrite <-(PA s);eapply eq_subst;[exact E|rewrite PA;exact T]. Defined.
Definition applications S K w root r:=alls 6 (width S)
 (clause (up_parameters 6 S) (up_parameters 6 K) (up 6 w) (up 6 root) (up 6 r) (ap (Var 5) (Var 4)) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma applications_ren S K w root r f:rename_formula f (applications S K w root r)=applications (rename_parameters f S) (rename_parameters f K)
 (rename_term f w) (rename_term f root) (rename_term f r).
Proof. unfold applications;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,clause_ren,ArithmeticBinaryConstructors.binary_rename,!up_parameters_rename,
 !ArithmeticBoundedClauseSyntax.up_rename,width_ren;reflexivity. Qed.
Lemma applications_bounded S K w root r:bounded (applications S K w root r).
Proof. unfold applications,clause;apply alls_bounded,bounded_imp;[unfold before;apply bounded_all,bounded_imp;[constructor|apply row_bounded]|].
 unfold point,input,frame,ArithmeticFusedSpineLength.entry,ArithmeticEnvironmentCodeBudget.result,ArithmeticRawExponentBudget.result,ArithmeticFusedCompactVariableOrigin.typed;
 repeat first [apply bounded_imp|apply bounded_and|apply typing_bounded|apply ArithmeticHereditaryNormalSyntax.normal_bounded|apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
Definition use G S K w root r f u n D c cv (A:derives G (applications S K w root r)):derives G (clause S K w root r (ap f u) n D c cv).
Proof.
 apply imp_intro,imp_intro. match goal with |-derives (?H::?I::?C) _=>pose proof (here (I::C) H) as H0 end.
 assert (HF:derives _ (typing S n D (ap f u) (srt c))) by (get H0).
 assert (NG:derives _ (natf S c cv)) by (get H0).
 pose (vs:=fun i:nat=>match i with 0=>cv|1=>c|2=>D|3=>n|4=>u|_=>f end).
 assert (NN:forall i,i<2->derives _ (Le (nth i [c;cv] Zero) (width S))) by
 (intros i Hi;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ Natural [c;cv] i NG)|apply ArithmeticDigitBounds.extend_left]).
 assert (TT:forall i,derives _ (Le (nth i [n;D;ap f u;srt c] Zero) (width S))) by
 (intro i;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [n;D;ap f u;srt c] i HF)|apply ArithmeticAdditionCancellation.extend_right]).
 assert (bound:forall i,i<6->derives (input S K w root r (ap f u) n D c cv::before (property S K w root r) (ap f u)::G) (Le (vs i) (width S))).
 { intros [|[|[|[|[|[|i]]]]]] V;try lia;[exact (NN 1 ltac:(lia))|exact (NN 0 ltac:(lia))|exact (TT 1)|exact (TT 0)| |].
   - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact (TT 2)].
   - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact (TT 2)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 6 _ (width S) _ vs bound (under _ _ _ (under _ _ _ A))) as J.
 rewrite clause_sub,!parameters_assign,!ArithmeticLocalAssignments.assign_up in J.
 eapply imp_elim;[eapply imp_elim;[exact J|apply under,here]|exact H0].
Defined.
End ArithmeticFusedNormalRetypingNeutral.
Print Assumptions ArithmeticFusedNormalRetypingNeutral.use.
