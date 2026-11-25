(** The two stamp graphs can use independently sized original syntax observers.
    A shift preserves each of the three stamp fields at arbitrary cutoff. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticRankStampShiftSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation mark:=ArithmeticRankedRedexProgram.fact.
Local Abbreviation fact:=ArithmeticCheckerFacts.fact.
Local Abbreviation query:=ArithmeticRankedRedexProgram.query.
Definition side (p:fs) (dest:bool) j:=match j with 0=>if dest then p 4 else p 0|1=>if dest then p 5 else p 1|2=>if dest then p 2 else p 6|_=>if dest then Succ (p 3) else p 7 end.
Definition width (p:fs):=Succ (Add (p 0) (p 3)).
Definition capacity (w:term):=query w w w w w w.
Definition moved (p:fs) k t u:=fact (p 2) (Succ (p 3)) Shift [k;t;u].
Definition scoped (p:fs) n t:=fact (p 2) (Succ (p 3)) Scope [n;t].
Definition point (p:fs) t d n l g h k u:=Imp (mark (p 1) (p 0) d n t l g h)
  (Imp (moved p k t u) (Imp (scoped p (Succ n) u) (mark (p 5) (p 4) d (Succ n) u l g h))).
Definition at_code (p:fs) t:=alls 7 (width p) (point (ren (fun j=>7+j) p) (up 7 t) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property p:=at_code (ren S p) (Var 0).
Definition setup G (p:fs):Type:=
 (derives G (ArithmeticRankedRedexCases.model_at (side p false)) *
  derives G (ArithmeticRankedRedexCases.model_at (side p true)) *
  derives G (ArithmeticCheckerFacts.model (p 3) (p 2) (Succ (p 3))) *
  derives G (Le (capacity (width p)) (p 4)))%type.
Lemma point_ext p q t d n l g h k u (E:forall j,p j=q j):point p t d n l g h k u=point q t d n l g h k u.
Proof. unfold point,moved,scoped;repeat rewrite E;reflexivity. Qed.
Lemma point_rename p t d n l g h k u f:rename_formula f (point p t d n l g h k u)=point (ren f p) (rename_term f t) (rename_term f d) (rename_term f n) (rename_term f l) (rename_term f g) (rename_term f h) (rename_term f k) (rename_term f u).
Proof. unfold point,moved,scoped;cbn [rename_formula];rewrite !ArithmeticRankedRedexProgram.fact_rename,!ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma point_subst p t d n l g h k u f:subst_formula f (point p t d n l g h k u)=point (sub f p) (subst_term f t) (subst_term f d) (subst_term f n) (subst_term f l) (subst_term f g) (subst_term f h) (subst_term f k) (subst_term f u).
Proof. unfold point,moved,scoped;cbn [subst_formula];rewrite !ArithmeticRankedRedexProgram.fact_subst,!ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma at_ext p q t (E:forall j,p j=q j):at_code p t=at_code q t.
Proof. unfold at_code,width;rewrite (E 0),(E 3);f_equal;apply point_ext;intro j;unfold ren;rewrite E;reflexivity. Qed.
Lemma at_rename p t f:rename_formula f (at_code p t)=at_code (ren f p) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_rename;f_equal;apply point_ext;intro j;apply up_rename. Qed.
Lemma at_subst p t f:subst_formula f (at_code p t)=at_code (sub f p) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,lifted_up;f_equal;apply point_ext;intro j;apply lifted_up. Qed.
Lemma property_inst p t:inst t (property p)=at_code p t.
Proof. unfold property,inst;rewrite at_subst;apply at_ext;intro j;apply instantiate_shift_term. Qed.
Lemma property_rename p f:rename_formula (lift_rename f) (property p)=property (ren f p).
Proof. unfold property;rewrite at_rename;apply at_ext;intro j;apply rename_shift. Qed.
Definition budgets G (p:fs):derives G (And (Le (Succ (p 0)) (width p)) (Le (p 3) (width p))).
Proof. apply and_intro;[apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticAdditionCancellation.extend_right|eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticCallBounds.forget_successor,reflexive]]. Defined.
Definition use G p t d n l g h k u (R:derives G (at_code p t))
 (E:derives G (mark (p 1) (p 0) d n t l g h)) (S:derives G (moved p k t u)) (C:derives G (scoped p (Succ n) u)):
 derives G (mark (p 5) (p 4) d (Succ n) u l g h).
Proof.
 pose (s:=fun i=>nth i [u;k;h;g;l;n;d] Zero).
 pose proof (budgets G p) as b.
 assert (a:forall j,derives G (Le (nth j [d;n;t;l;g;h] Zero) (width p))).
 { intros j;eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G (p 1) (Succ (p 0)) Context [d;n;t;l;g;h] j E)|apply ArithmeticCallBounds.forget_successor;eapply and_left;exact b]. }
 assert (v:forall j,derives G (Le (nth j [k;t;u] Zero) (width p))).
 { intros j;eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G (p 2) (Succ (p 3)) Shift [k;t;u] j S)|eapply and_right;exact b]. }
 assert (bounds:forall j,j<7->derives G (Le (s j) (width p))) by (intros [|[|[|[|[|[|[|j]]]]]]] z;try lia;first [exact (v 2)|exact (v 0)|exact (a 5)|exact (a 4)|exact (a 3)|exact (a 1)|exact (a 0)]).
 pose proof (assigned 7 G _ _ s bounds R) as r;rewrite point_subst,assign_up,(point_ext _ p _ _ _ _ _ _ _ _ (fun j=>assign_up 7 s (p j))) in r;exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ r E) S) C).
Defined.
Definition child G p t a d n l g h k u (I:derives G (before (property p) t)) (LT:derives G (Le (Succ a) t))
 (E:derives G (mark (p 1) (p 0) d n a l g h)) (S:derives G (moved p k a u)) (C:derives G (scoped p (Succ n) u)):
 derives G (mark (p 5) (p 4) d (Succ n) u l g h).
Proof. pose proof (ArithmeticPrefixRules.use_row G _ t a I LT) as r;rewrite property_inst in r;exact (use G p a d n l g h k u r E S C). Defined.
End ArithmeticRankStampShiftSyntax.
Print Assumptions ArithmeticRankStampShiftSyntax.child.
