(** Functionality compares two real copy graphs at every old decoration,
    including old product labels with arbitrary numeric fields. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStampCopyAgreementSyntax ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticStampCopyUnrankedSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticStampCopyAgreementSyntax.ArithmeticStampCopyAgreementSyntax.
Local Abbreviation fs:=(nat->term).
Definition every p t:=alls 1 (limit p)(at_code (ren S p)(up 1 t)(Var 0)).
Definition property p:=every (ren S p)(Var 0).
Definition prior p t:=before (property p) t.
Lemma every_bounded p t:bounded (every p t).
Proof. apply alls_bounded,alls_bounded,bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|apply bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|constructor]]. Qed.
Lemma every_ext p q t (E:forall i,p i=q i):every p t=every q t.
Proof. unfold every,limit;rewrite (E 4),(E 8);f_equal;apply at_ext;intro i;unfold ren;rewrite E;reflexivity. Qed.
Lemma every_ren p t f:rename_formula f (every p t)=every (ren f p)(rename_term f t).
Proof. unfold every;rewrite all_block_rename,at_ren,up_rename;f_equal;apply at_ext;intro i;apply up_rename. Qed.
Lemma every_sub p t f:subst_formula f (every p t)=every (sub f p)(subst_term f t).
Proof. unfold every;rewrite ArithmeticUniversalBlocks.block_subst,at_sub,lifted_up;f_equal;apply at_ext;intro i;apply lifted_up. Qed.
Lemma property_inst p t:inst t (property p)=every p t.
Proof. unfold property,inst;rewrite every_sub;apply every_ext;intro i;apply instantiate_shift_term. Qed.
Lemma property_ren p f:rename_formula (lift_rename f)(property p)=property (ren f p).
Proof. unfold property;rewrite every_ren;apply every_ext;intro i;apply rename_shift. Qed.
Lemma prior_ren p t f:rename_formula f (prior p t)=prior (ren f p)(rename_term f t).
Proof. unfold prior;rewrite before_rename,property_ren;reflexivity. Qed.
Definition select G p t l k a (I:derives G (every p t))(O:derives G (cp p false k t l a)):derives G (at_code p t l).
Proof.
 pose (s:=fun _:nat=>l);assert (w:forall i,i<1->derives G (Le (s i)(limit p))) by (intros;eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G (p 5)(Succ(p 4)) Context [p 12;k;t;l;a] 3 O)|apply ArithmeticAdditionCancellation.extend_right]).
 pose proof (assigned 1 G _ _ s w I) as r;rewrite at_sub,assign_up,(at_ext _ p _ _ (fun i=>assign_up 1 s (p i))) in r;exact r.
Defined.
Definition child G p t x l k a (H:derives G (prior p t))(D:derives G (Le (Succ x) t))(O:derives G (cp p false k x l a)):derives G (at_code p x l).
Proof. pose proof (ArithmeticPrefixRules.use_row G _ t x H D) as r;rewrite property_inst in r;exact (select _ _ _ _ _ _ r O). Defined.
End ArithmeticStampCopyUnrankedSyntax.
Print Assumptions ArithmeticStampCopyUnrankedSyntax.child.
