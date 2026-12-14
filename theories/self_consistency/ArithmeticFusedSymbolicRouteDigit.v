(** At every prefix of a zero-action route, the real raw value is the
    corresponding digit of a fixed reverse ordinary history. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticHornModelSubstitution ArithmeticWorkerConstructionModelActions ArithmeticLeastModelSubstitution ArithmeticRelativeHornSyntax ArithmeticCheckerFacts
 ArithmeticParallelPassObservation ArithmeticWorkerBodyParallelProgram ArithmeticParallelPassExistence ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors
 ArithmeticRetainedRouteSyntax ArithmeticOccurrenceRouteInduction ArithmeticRankedOccurrenceInduction ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal
 ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant ArithmeticLambdaWorkerProfile ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedSymbolicSweepErasure.
Module ArithmeticFusedSymbolicRouteDigit.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation marked:=ArithmeticRetainedRouteSyntax.pass. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation prepared:=ArithmeticFusedSymbolicSweepErasure.prepared. Local Abbreviation sweep:=ArithmeticLiftedPassProgram.fact.
Local Abbreviation mk:=ArithmeticRankedOccurrenceInduction.Motive.
Definition ordinary (p:fs) i:=p (20+i).
Definition observation (p:fs):=And (digitF (p 17)(Succ(ordinary p 0))(p 13)(p 15))
 (ArithmeticNormalHistorySyntax.rows (ordinary p 0)(ordinary p 5)(p 14)(p 17)(p 13)).
Definition ready (p:fs):=And (prepared (marked p)(ordinary p))(observation p).
Lemma ready_ren p f:rename_formula f (ready p)=ready (ren f p).
Proof. unfold ready,observation;cbn [rename_formula];rewrite ArithmeticFusedSymbolicSweepErasure.prepared_ren,bounded_digit_rename,ArithmeticNormalHistorySyntax.rows_rename;reflexivity. Qed.
Definition setup:ArithmeticRankedOccurrenceInduction.motive.
Proof.
 refine (mk (fun p _ _ _ _ _ _=>ready p) _ _ _ _).
 - intros;unfold ready;apply bounded_and;[|apply bounded_and;[apply digit_bounded|apply ArithmeticNormalHistorySyntax.rows_bounded]].
   unfold prepared;apply bounded_and;[|apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|]].
   + apply ArithmeticLeastModelSubstitution.least_bounded;constructor;apply ArithmeticRelativeHornSyntax.operator_bounded.
   + unfold ArithmeticParallelPassObservation.frame;apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|].
     apply bounded_and;[apply ArithmeticWorkerConstructionModelActions.normalized_bounded|].
     apply ArithmeticLeastModelSubstitution.least_bounded;constructor;apply ArithmeticRelativeHornSyntax.operator_bounded.
 - intros p q d w n u a h e;unfold ready,observation,prepared,ArithmeticLiftedPassConstructors.tables,ArithmeticParallelPassObservation.frame,ordinary,marked;
   repeat rewrite e;reflexivity.
 - intros;apply ready_ren.
 - intros;unfold ready,observation,prepared,ArithmeticLiftedPassConstructors.tables,ArithmeticParallelPassObservation.frame;cbn [subst_formula];
   rewrite bounded_digit_subst,ArithmeticNormalHistorySyntax.rows_subst,ArithmeticLiftedPassProgram.model_sub,!ArithmeticHornModelSubstitution.original_model_subst,
   ArithmeticWorkerConstructionModelActions.normalized_subst,ArithmeticParallelPassExistence.pass_model_subst;reflexivity.
Defined.
Definition lookup L M len d u:=BAll len (Imp (Eq (Add (shift_term d)(Var 0))(shift_term len))(digitF (shift_term L)(Succ(shift_term M))(Var 0)(shift_term u))).
Lemma lookup_ren L M len d u f:rename_formula f (lookup L M len d u)=lookup (rn f L)(rn f M)(rn f len)(rn f d)(rn f u).
Proof. unfold lookup,BAll;cbn [rename_formula rename_term];rewrite bounded_digit_rename;cbn [rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma lookup_sub L M len d u f:subst_formula f (lookup L M len d u)=lookup (st f L)(st f M)(st f len)(st f d)(st f u).
Proof. unfold lookup,BAll;cbn [subst_formula subst_term];rewrite bounded_digit_subst;cbn [subst_term lift_subst];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Definition target:ArithmeticRankedOccurrenceInduction.motive.
Proof.
 refine (mk (fun p d w n u _ _=>Imp (Eq w Zero)(And (Eq n(p 14))(lookup (p 17)(ordinary p 0)(p 13)d u))) _ _ _ _).
 - intros;apply bounded_imp;[constructor|apply bounded_and;[constructor|apply bounded_all,bounded_imp;[constructor|apply digit_bounded]]].
 - intros p q d w n u a h e;unfold ordinary;rewrite (e 14),(e 17),(e 13),(e (20+0));reflexivity.
 - intros;cbn [rename_formula];rewrite lookup_ren;reflexivity.
 - intros;cbn [subst_formula];rewrite lookup_sub;reflexivity.
Defined.
Definition at_index G L M len d i u (H:derives G (lookup L M len d u))(bound:derives G (Le i len))(pos:derives G (Eq (Add d i) len)):
 derives G (digitF L (Succ M) i u).
Proof. pose proof (all_elim G _ i H) as a;unfold inst in a;cbn [subst_formula subst_term replace_zero] in a;rewrite bounded_digit_subst in a;
 cbn [subst_term replace_zero] in a;rewrite !instantiate_shift_term in a;exact (imp_elim _ _ _ (imp_elim _ _ _ a bound) pos). Defined.
Definition initial G p (M:derives G (ready p)):derives G (lookup (p 17)(ordinary p 0)(p 13) Zero (p 15)).
Proof.
 pose proof (renaming _ _ S (and_left _ _ _ (and_right _ _ _ M))) as z;rewrite bounded_digit_rename in z.
 apply all_intro,imp_intro,imp_intro;eapply ArithmeticNormalHistoryTraversal.digit_index;[|do 2 apply under;exact z].
 apply symmetry;eapply transitivity;[apply symmetry;apply ArithmeticAdditionOrder.left_zero|apply here].
Defined.
Definition advance G p i n x a y b (M:derives G (ready p))(level:derives G (Eq n (p 14)))
 (room:derives G (Le (Succ i)(p 13)))(digit:derives G (digitF (p 17)(Succ(ordinary p 0))(Succ i)x))
 (step:derives G (sweep (p 6)(p 7)n x a y b)):derives G (digitF (p 17)(Succ(ordinary p 0))i y).
Proof.
 pose (cfg:=ArithmeticParallelHistoryInvariantSyntax.Config (ordinary p 0)(ordinary p 5)(p 14)(p 17)(p 13)(p 18)(ArithmeticParallelHistoryInvariantSyntax.Pinned (p 18))).
 eapply (ArithmeticParallelHistoryInvariant.open_previous G cfg i x);[exact room|exact (and_right _ _ _ (and_right _ _ _ M))|exact digit|].
 intros J f mv v dg pass;rewrite bounded_digit_rename.
 pose proof (mv _ M) as mm;rewrite ready_ren in mm. pose proof (mv _ level) as lv;cbn [rename_formula] in lv.
 pose proof (mv _ step) as rr;rewrite ArithmeticLiftedPassProgram.fact_ren in rr.
 eapply ArithmeticLambdaWorkerProfile.digit_value;[|exact dg];apply symmetry.
 eapply (ArithmeticFusedSymbolicSweepErasure.agree J (marked (ren f p))(ordinary (ren f p))(rn f n)(rn f x)(rn f a)(rn f y)(rn f b) v);
 [eapply and_left;exact mm|exact rr|eapply ArithmeticFusedSymbolicSweepErasure.depth_at;[apply symmetry;exact lv|apply or_right;exact pass]].
Qed.
End ArithmeticFusedSymbolicRouteDigit.
Print Assumptions ArithmeticFusedSymbolicRouteDigit.advance.
