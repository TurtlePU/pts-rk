(** An application either retains both original operand routes, or an actual
    contraction of that caller starts a suffix leading to the current term.
    The two words and their lengths concatenate exactly. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticRankedRedexProgram ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassCases ArithmeticStampCopyProgram ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRoutes ArithmeticOccurrenceWordSuffix ArithmeticOccurrenceRouteAlternatives ArithmeticOccurrenceRouteInduction ArithmeticRetainedRouteSyntax ArithmeticRankedOccurrenceInduction ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticApplicationRouteSplitSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation mark:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation live:=ArithmeticOccurrenceRouteLive.live.
Local Abbreviation width:=ArithmeticOccurrenceRouteBudget.width.
Local Abbreviation head:=ArithmeticOccurrenceRouteInduction.head.
Local Abbreviation pass:=ArithmeticRetainedRouteSyntax.pass.
Local Abbreviation obs:=ArithmeticLiftedPassCases.observations.
Local Abbreviation beta:=ArithmeticLiftedPassProgram.Beta.
Local Abbreviation matchword:=ArithmeticOccurrenceWordSuffix.matches.
Local Abbreviation evt:=ArithmeticLiftedPassProgram.fact.
Definition kept (p:fs) d w n u a (s:fs):=And (Eq u (app(s 0)(s 1)))(And (Eq a (mark (p 21)(s 2)(s 3)))
 (And (live p (p 12)d w (p 14)(p 17)(p 19)n (s 0)(s 2))(live p (p 12)d w (p 14)(p 18)(p 20)n (s 1)(s 3)))).
Definition prefix (p s:fs):=And (head p (s 18)(s 19)(s 0)(app(s 1)(s 2))(mark(s 5)(s 3)(s 4)))
 (And (evt (p 6)(p 7)(s 0)(app(s 1)(s 2))(mark(s 5)(s 3)(s 4))(s 12)(s 13))(And (obs (pass p) beta s)
 (And (live p (p 12)(Succ(s 18))(s 19)(p 14)(p 17)(p 19)(s 0)(lam(s 7)(s 11))(bind(s 14)(s 15)(s 16)(s 17)))
 (live p (p 12)(Succ(s 18))(s 19)(p 14)(p 18)(p 20)(s 0)(s 8)(s 10))))).
Definition fallen (p:fs) d w n u a (s:fs):=And (prefix p s)(And (matchword (width(p 12))(Succ(s 18))(s 19)(s 20)(s 21)d w)
 (And (Le (s 20) d)(live p (p 12)(s 20)(s 21)(s 0)(s 12)(s 13)n u a))).
Definition ar (ret:bool):=if ret then 22 else 4.
Definition body (ret:bool):=if ret then fallen else kept.
Local Ltac unpack:=unfold kept,fallen,prefix,head,pass,obs,ArithmeticLiftedPassConstructors.first,ArithmeticLiftedPassConstructors.second,ArithmeticLiftedPassConstructors.seen,ArithmeticLiftedPassConstructors.actual_copy,ArithmeticLiftedPassConstructors.beta_op,ArithmeticLiftedPassProgram.function,ArithmeticLiftedPassProgram.function_label,ArithmeticLiftedPassProgram.depth,matchword,ArithmeticOccurrenceWordSuffix.join.
Local Ltac actions:=cbn [rename_formula subst_formula rename_term subst_term];repeat first [rewrite ArithmeticOccurrenceRouteLive.live_ren|rewrite ArithmeticRetainedRouteSyntax.live_sub|rewrite ArithmeticLiftedPassProgram.fact_ren|rewrite ArithmeticLiftedPassProgram.fact_sub|rewrite ArithmeticOccurrenceRoutes.track_ren|rewrite ArithmeticOccurrenceRoutes.track_sub|rewrite ArithmeticCheckerFacts.fact_rename|rewrite ArithmeticCheckerFacts.fact_subst|rewrite ArithmeticStampCopyProgram.copied_rename|rewrite ArithmeticStampCopyProgram.copied_subst|rewrite binary_rename|rewrite ArithmeticContextInsertionSyntax.binary_subst|rewrite ArithmeticOccurrenceRouteLive.width_ren|rewrite ArithmeticRetainedRouteSyntax.width_sub];unfold bind,mark;repeat first [rewrite ArithmeticCallSyntax.pair_rename|rewrite ArithmeticCallSyntax.pair_subst|rewrite binary_rename|rewrite ArithmeticContextInsertionSyntax.binary_subst];reflexivity.
Lemma body_ren b p d w n u a s f:rename_formula f (body b p d w n u a s)=body b (ren f p)(rn f d)(rn f w)(rn f n)(rn f u)(rn f a)(ren f s).
Proof. destruct b;unfold body;unpack;actions. Qed.
Lemma body_sub b p d w n u a s f:subst_formula f (body b p d w n u a s)=body b (sub f p)(st f d)(st f w)(st f n)(st f u)(st f a)(sub f s).
Proof. destruct b;unfold body;unpack;actions. Qed.
Lemma body_ext b p q d w n u a s v (F:forall i,p i=q i)(S:forall i,i<ar b->s i=v i):body b p d w n u a s=body b q d w n u a v.
Proof. destruct b;unfold body;unpack;unfold live,ArithmeticOccurrenceRoutes.track;repeat rewrite F;repeat rewrite S by (cbn;lia);reflexivity. Qed.
Lemma body_bounded b p d w n u a s:bounded (body b p d w n u a s).
Proof. destruct b;unfold body;unpack;unfold live,ArithmeticOccurrenceRouteBudget.short,ArithmeticOccurrenceRouteLive.triple;repeat first [apply bounded_and|apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
Definition clauses:=ArithmeticOccurrenceRouteAlternatives.Cases ar body body_ext body_ren body_sub body_bounded.
Definition branch:=ArithmeticOccurrenceRouteAlternatives.branch clauses.
Definition output:=ArithmeticOccurrenceRouteAlternatives.output clauses.
Definition branch_ext:=ArithmeticOccurrenceRouteAlternatives.branch_ext clauses.
Definition branch_ren:=ArithmeticOccurrenceRouteAlternatives.branch_ren clauses.
Definition branch_sub:=ArithmeticOccurrenceRouteAlternatives.branch_sub clauses.
Definition branch_bounded:=ArithmeticOccurrenceRouteAlternatives.branch_bounded clauses.
Definition target:=ArithmeticOccurrenceRouteAlternatives.target clauses.
Definition pack:=ArithmeticOccurrenceRouteAlternatives.pack clauses.
Definition open_branch:=ArithmeticOccurrenceRouteAlternatives.open_branch clauses.
End ArithmeticApplicationRouteSplitSyntax.
Print Assumptions ArithmeticApplicationRouteSplitSyntax.pack.
